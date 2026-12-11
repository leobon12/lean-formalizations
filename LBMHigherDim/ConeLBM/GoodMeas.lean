import LBMHigherDim.ConeLBM.Good
import LBMHigherDim.LBM.Moll
import LBMHigherDim.Spectral.Basic

/-!
# Measurability of the good sets (blueprint L6, Lemma L6.8a (i), (ii), "Measurability")

* `IsRatPowerBound ν a`: the local power ball bound at countably many centres (a dense sequence) and rational radii.
  `isRatPowerBound_of_isLocalPowerBound`, `isLocalPowerBound_of_isRatPowerBound` (`a ≥ 0`; inner approximation of an open
  ball by balls with dense centres and rational radii, Lemma L6.8a (a)).
* `isKatoPB_iff_rat` (`d ≥ 2`): `𝒦_pb` = locally finite and a rational power bound with a rational exponent `> d − 2`
  (Lemma L6.8a (i)); `measurableSet_isKatoPB`: `𝒦` is measurable for the Giry σ-algebra.
* `measurableSet_coneGoodSet` (`d ≥ 2`): `𝒢_cl` is measurable (Lemma L6.8a (ii)): the clock is jointly measurable in
  (measure, path) on the locally finite measures (`measurable_pcafClock_locFinCut`), and `(ν, y) ↦ P_y(E^ν)` is jointly
  measurable (Tonelli, `measurable_measure_prodMk_left`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The local power ball bound at the centres of the dense sequence of `ℝ^d` and rational radii (Lemma L6.8a (i)). -/
def IsRatPowerBound (ν : Measure (Euc d)) (a : ℝ) : Prop :=
  ∀ R : ℕ, ∃ C : ℕ, ∀ k : ℕ, ‖denseSeq (Euc d) k‖ < R + 1 → ∀ r : ℚ, 0 < r → (r : ℝ) ≤ 1 →
    ν (ball (denseSeq (Euc d) k) r) ≤ ENNReal.ofReal (C * (r : ℝ) ^ a)

theorem isRatPowerBound_of_isLocalPowerBound {ν : Measure (Euc d)} {a : ℝ} (h : IsLocalPowerBound ν a) :
    IsRatPowerBound ν a := by
  intro R
  obtain ⟨C, hC⟩ := h ((R : ℝ) + 1) (by positivity)
  refine ⟨⌈max C 0⌉₊, fun k hk r hr0 hr1 => ?_⟩
  have hx : denseSeq (Euc d) k ∈ closedBall (0 : Euc d) ((R : ℝ) + 1) := by
    rw [mem_closedBall_zero_iff]; exact hk.le
  refine (hC _ hx r ⟨by exact_mod_cast hr0, hr1⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have hra : 0 ≤ (r : ℝ) ^ a := Real.rpow_nonneg (by exact_mod_cast hr0.le) a
  have : C ≤ (⌈max C 0⌉₊ : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
  exact mul_le_mul_of_nonneg_right this hra

theorem isLocalPowerBound_of_isRatPowerBound {ν : Measure (Euc d)} {a : ℝ} (ha : 0 ≤ a) (h : IsRatPowerBound ν a) :
    IsLocalPowerBound ν a := by
  intro R _
  obtain ⟨C, hC⟩ := h ⌈R⌉₊
  refine ⟨C, fun x hx r hr => ?_⟩
  obtain ⟨hr0, hr1⟩ := hr
  set ρ : ℕ → ℝ := fun n => r * (1 - 1 / ((n : ℝ) + 2)) with hρ
  have hρmono : Monotone fun n => ball x (ρ n) := by
    intro m n hmn
    refine ball_subset_ball ?_
    simp only [hρ]
    have h1 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) h1
    nlinarith
  have hU : ball x r = ⋃ n : ℕ, ball x (ρ n) := by
    ext y
    simp only [mem_iUnion, mem_ball]
    constructor
    · intro hy
      have hδ : 0 < r - dist y x := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist y x))
      refine ⟨n, ?_⟩
      simp only [hρ]
      have hn2 : r / (r - dist y x) < (n : ℝ) + 2 := by linarith
      have : r / ((n : ℝ) + 2) < r - dist y x := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ] at hn2
        linarith
      have e : r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) := by ring
      rw [e]; linarith
    · rintro ⟨n, hn⟩
      refine lt_of_lt_of_le hn ?_
      simp only [hρ]
      have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
  rw [hU, hρmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hε : 0 < r / (2 * ((n : ℝ) + 2)) := by positivity
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (Euc d)).exists_dist_lt x hε
  have hlow : ρ n + r / (2 * ((n : ℝ) + 2)) < r := by
    simp only [hρ]
    have e : r * (1 - 1 / ((n : ℝ) + 2)) + r / (2 * ((n : ℝ) + 2)) = r - r / (2 * ((n : ℝ) + 2)) := by
      field_simp; ring
    rw [e]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlow
  have hρ0 : 0 ≤ ρ n := by
    simp only [hρ]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    nlinarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hsub : ball x (ρ n) ⊆ ball (denseSeq (Euc d) k) q := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y (denseSeq (Euc d) k) ≤ dist y x + dist x (denseSeq (Euc d) k) := dist_triangle _ _ _
      _ < ρ n + r / (2 * ((n : ℝ) + 2)) := add_lt_add hy hk
      _ < q := hq1
  have hnorm : ‖denseSeq (Euc d) k‖ < (⌈R⌉₊ : ℝ) + 1 := by
    have h1 : ‖denseSeq (Euc d) k‖ ≤ ‖x‖ + dist x (denseSeq (Euc d) k) := by
      rw [dist_comm, dist_eq_norm]
      calc ‖denseSeq (Euc d) k‖ = ‖x + (denseSeq (Euc d) k - x)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖denseSeq (Euc d) k - x‖ := norm_add_le _ _
    have h2 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    have h3 : r / (2 * ((n : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h4 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    linarith
  calc ν (ball x (ρ n)) ≤ ν (ball (denseSeq (Euc d) k) q) := measure_mono hsub
    _ ≤ ENNReal.ofReal (C * (q : ℝ) ^ a) := hC k hnorm q (by exact_mod_cast hq0) (by linarith)
    _ ≤ ENNReal.ofReal (C * r ^ a) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C))
        exact Real.rpow_le_rpow hq0.le (by linarith) ha

/-- **Lemma L6.8a (i)**: `𝒦_pb` in countable form (`d ≥ 2`). -/
theorem isKatoPB_iff_rat (hd : 2 ≤ d) (ν : Measure (Euc d)) :
    IsKatoPB ν ↔ IsLocallyFiniteMeasure ν ∧ ∃ a : ℚ, (d : ℝ) - 2 < a ∧ IsRatPowerBound ν a := by
  have hd' : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  constructor
  · rintro ⟨hlf, a, ha, hb⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
    exact ⟨hlf, q, hq1, isRatPowerBound_of_isLocalPowerBound (hb.mono_exp hq2.le)⟩
  · rintro ⟨hlf, q, hq, hb⟩
    exact ⟨hlf, q, hq, isLocalPowerBound_of_isRatPowerBound (by linarith) hb⟩

theorem measurableSet_isRatPowerBound (a : ℝ) :
    MeasurableSet {ν : Measure (Euc d) | IsRatPowerBound ν a} := by
  have e : {ν : Measure (Euc d) | IsRatPowerBound ν a} = ⋂ R : ℕ, ⋃ C : ℕ, ⋂ k : ℕ,
      ⋂ (_ : ‖denseSeq (Euc d) k‖ < R + 1), ⋂ r : ℚ, ⋂ (_ : 0 < r), ⋂ (_ : (r : ℝ) ≤ 1),
        {ν : Measure (Euc d) | ν (ball (denseSeq (Euc d) k) r) ≤ ENNReal.ofReal (C * (r : ℝ) ^ a)} := by
    ext ν; simp only [IsRatPowerBound, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [e]
  exact MeasurableSet.iInter fun R => MeasurableSet.iUnion fun C => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_le (Measure.measurable_coe measurableSet_ball) measurable_const

/-- **Lemma L6.8a, measurability of `𝒦`** (`d ≥ 2`). -/
theorem measurableSet_isKatoPB (hd : 2 ≤ d) : MeasurableSet {ν : Measure (Euc d) | IsKatoPB ν} := by
  have e : {ν : Measure (Euc d) | IsKatoPB ν} = {ν | IsLocallyFiniteMeasure ν} ∩
      ⋃ a : ℚ, {ν | (d : ℝ) - 2 < a ∧ IsRatPowerBound ν a} := by
    ext ν; simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, isKatoPB_iff_rat hd]
  rw [e]
  refine (measurableSet_isLocallyFinite (M := id) measurable_id).inter (MeasurableSet.iUnion fun a => ?_)
  by_cases ha : (d : ℝ) - 2 < a
  · simp only [ha, true_and]; exact measurableSet_isRatPowerBound _
  · simp only [ha, false_and, setOf_false]; exact MeasurableSet.empty

/-- `(ν, y) ↦ P_y(E^ν)` is measurable for a measurable `E ⊆ 𝔐 × C(ℝ₊, ℝ^d)` (Tonelli; `P_y = (pathFrom y)_# P₀`). -/
theorem measurable_bm_section {E : Set (Measure (Euc d) × BrownianPath d)} (hE : MeasurableSet E) :
    Measurable fun p : Measure (Euc d) × Euc d => bm p.2 {b | (p.1, b) ∈ E} := by
  have hS : MeasurableSet {q : (Measure (Euc d) × Euc d) × BrownianPath d |
      (q.1.1, GMCTilings.pathFrom q.1.2 q.2) ∈ E} := by
    refine hE.preimage ((measurable_fst.comp measurable_fst).prodMk ?_)
    exact GMCTilings.measurable_pathFrom_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have e : (fun p : Measure (Euc d) × Euc d => bm p.2 {b | (p.1, b) ∈ E}) =
      fun p => euclideanWienerLaw d (Prod.mk p ⁻¹' {q : (Measure (Euc d) × Euc d) × BrownianPath d |
        (q.1.1, GMCTilings.pathFrom q.1.2 q.2) ∈ E}) := by
    funext p
    rw [bm_eq_map_pathFrom', Measure.map_apply (GMCTilings.measurable_pathFrom p.2)
      (show MeasurableSet {b | (p.1, b) ∈ E} from measurable_prodMk_left hE)]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left hS

/-- The set `E⁰ = {(ν, b) : F^ν_b(1/(n+1)) = 0 for some n}` (clock of the locally finite cut of `ν`). -/
def clockZeroSet (d : ℕ) : Set (Measure (Euc d) × BrownianPath d) :=
  {p | ∃ n : ℕ, pcafClock (locFinCut id p.1) p.2 (1 / ((n : ℝ≥0) + 1)) = 0}

/-- The set `E^∞ = {(ν, b) : F^ν_b bounded}` (clock of the locally finite cut of `ν`). -/
def clockBddSet (d : ℕ) : Set (Measure (Euc d) × BrownianPath d) :=
  {p | ¬ ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0∞) < pcafClock (locFinCut id p.1) p.2 m}

theorem measurableSet_clockZeroSet : MeasurableSet (clockZeroSet d) := by
  have e : clockZeroSet d = ⋃ n : ℕ, {p : Measure (Euc d) × BrownianPath d |
      pcafClock (locFinCut id p.1) p.2 (1 / ((n : ℝ≥0) + 1)) = 0} := by
    ext p; simp only [clockZeroSet, mem_ofPred_eq, mem_iUnion]
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_eq_fun (measurable_pcafClock_locFinCut measurable_id _) measurable_const

theorem measurableSet_clockBddSet : MeasurableSet (clockBddSet d) := by
  have e : clockBddSet d = (⋂ n : ℕ, ⋃ m : ℕ, {p : Measure (Euc d) × BrownianPath d |
      (n : ℝ≥0∞) < pcafClock (locFinCut id p.1) p.2 m})ᶜ := by
    ext p; simp only [clockBddSet, mem_ofPred_eq, mem_compl_iff, mem_iInter, mem_iUnion]
  rw [e]
  exact (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    measurableSet_lt measurable_const (measurable_pcafClock_locFinCut measurable_id _)).compl

/-- `𝒢_cl` in terms of the measurable sets `E⁰`, `E^∞`. -/
theorem coneGoodSet_eq (hd : 2 ≤ d) : coneGoodSet d = {ν | IsKatoPB ν} ∩ {ν | ν {0} = 0} ∩
    {ν | GMCTilings.refLaw d {y | bm y {b | (ν, b) ∈ clockZeroSet d} ≠ 0} = 0} ∩
    {ν | bm 0 {b | (ν, b) ∈ clockBddSet d} = 0} := by
  ext ν
  simp only [coneGoodSet, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hK, h0, hA, hB⟩
    have e : locFinCut id ν = ν := locFinCut_of_isLocallyFinite (M := id) hK.1
    refine ⟨⟨⟨hK, h0⟩, ?_⟩, ?_⟩
    · rw [← ae_iff]
      filter_upwards [hA] with y hy
      rw [ae_iff] at hy
      convert hy using 2
      ext b; simp [clockZeroSet, e]
    · rw [ae_iff] at hB
      convert hB using 2
      have := hK.1
      ext b; simp only [clockBddSet, mem_ofPred_eq, e, tendsto_pcafClock_iff]
  · rintro ⟨⟨⟨hK, h0⟩, hA⟩, hB⟩
    have e : locFinCut id ν = ν := locFinCut_of_isLocallyFinite (M := id) hK.1
    refine ⟨hK, h0, ?_, ?_⟩
    · rw [← ae_iff] at hA
      filter_upwards [hA] with y hy
      rw [ae_iff]
      convert hy using 2
      ext b; simp [clockZeroSet, e]
    · rw [ae_iff]
      convert hB using 2
      have := hK.1
      ext b; simp only [clockBddSet, mem_ofPred_eq, e, tendsto_pcafClock_iff]

/-- **Lemma L6.8a, measurability of `𝒢_cl`** (`d ≥ 2`). -/
theorem measurableSet_coneGoodSet (hd : 2 ≤ d) : MeasurableSet (coneGoodSet d) := by
  rw [coneGoodSet_eq hd]
  refine (((measurableSet_isKatoPB hd).inter ?_).inter ?_).inter ?_
  · exact measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton 0)) measurable_const
  · have hf := measurable_bm_section (measurableSet_clockZeroSet (d := d))
    have hT : MeasurableSet {p : Measure (Euc d) × Euc d | bm p.2 {b | (p.1, b) ∈ clockZeroSet d} ≠ 0} :=
      (measurableSet_eq_fun hf measurable_const).compl
    exact measurableSet_eq_fun (measurable_measure_prodMk_left hT) measurable_const
  · have hf := measurable_bm_section (measurableSet_clockBddSet (d := d))
    exact measurableSet_eq_fun (hf.comp (measurable_id.prodMk measurable_const)) measurable_const

end LBMHigherDim
