import ParameterizedWalk.Capacity.QuasiContinuity
import ParameterizedWalk.Capacity.PCAFLocal

/-!
# The complement of the fine support of the PCAF is quasi-open (step (Q) of bridge B1; packet PW2-C1)

For `µ` with the decay condition on a bounded open `D` and `A = measurePCAF µ D`, the set
`N = notFullSupportSet D A` is **quasi-open** (`isQuasiOpen_notFullSupportSet`). With `µ(N) = 0`
(`measure_notFullSupportSet_eq_zero`) this is [FOT11] Theorem 5.1.5 in the form used by bridge B1.

Proof. Localise `µ' = µ|_{B̄_ρ(z)}` and `A' = measurePCAF µ' D`, `W = B_{2ρ}(z) ⋐ D`:
* `A = A'` before the exit from `B_ρ(z)`, for every path (`measurePCAF_restrict_eq`), and `A' ≤ A` a.s.
  (`ae_measurePCAF_restrict_le`);
* `fkLimit µ' = P_·(A'_{T_W} = 0)` on `W̄` (`fkLimit_eq_prob`), whose level sets are quasi-open
  (`isQuasiOpen_fkLimit_gt`);
* `N = ⋃ (B_ρ(z) ∩ {c < fkLimit µ'})` over a countable family of `(z, ρ, c)` (`notFullSupportSet_eq_iUnion`).
-/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Countable unions of quasi-open sets are quasi-open (any countable index type). -/
theorem IsQuasiOpen.iUnion_countable {ι : Type*} [Countable ι] {D : Set (Euc d)} {A : ι → Set (Euc d)}
    (h : ∀ i, IsQuasiOpen D (A i)) : IsQuasiOpen D (⋃ i, A i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using (isQuasiOpen_empty : IsQuasiOpen D (∅ : Set (Euc d)))
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have : (⋃ i, A i) = ⋃ n, A (f n) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨n, rfl⟩ := hf i
        exact ⟨n, hi⟩
      · rintro ⟨n, hn⟩
        exact ⟨f n, hn⟩
    rw [this]
    exact IsQuasiOpen.iUnion fun n => h (f n)

theorem decayCondition_restrict {D S : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}
    (h : DecayCondition D μ δ C) : DecayCondition D (μ.restrict S) δ C :=
  ⟨h.1, h.2.1, h.2.2.1, fun z hz r hr0 hr1 => (Measure.restrict_le_self _).trans (h.2.2.2 z hz r hr0 hr1)⟩

/-- **Localisation**: before the exit from `B_ρ(z)`, the PCAF of `µ` equals the PCAF of `µ|_{B̄_ρ(z)}`. -/
theorem measurePCAF_eq_restrict_closedBall (hd : 1 ≤ d) {μ : Measure (Euc d)} [IsFiniteMeasure μ] {D : Set (Euc d)}
    {z : Euc d} {ρ : ℝ} {f : BrownianPath d} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < pathExitTime (ball z ρ) f) :
    measurePCAF μ D f t = measurePCAF (μ.restrict (closedBall z ρ)) D f t := by
  rw [measurePCAF_restrict_eq hd isOpen_ball ht, measurePCAF_restrict_eq (μ := μ.restrict (closedBall z ρ)) hd
    isOpen_ball ht, Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 ball_subset_closedBall]

/-- **Monotonicity in the measure**, almost surely: `A^{µ|_S} ≤ A^µ`. -/
theorem ae_measurePCAF_restrict_le (hd : 2 ≤ d) {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) (S : Set (Euc d)) {x : Euc d}
    (hx : x ∈ D) : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0,
      measurePCAF (μ.restrict S) D (startAt x ω) t ≤ measurePCAF μ D (startAt x ω) t := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, R, A, hA, hDR, hμR, hglobal⟩ := h.setup hd1 hDb hμ
  filter_upwards [ae_tendstoUniformly_pcafApprox hd hμR hA.le h.1 h.2.1 hglobal hD hDR hx] with ω ⟨ℓ, hℓ⟩ t
  exact measurePCAF_mono_of_tendsto hd1 (Measure.restrict_le_self) (hℓ.tendsto_at t)

/-- `fkLimit = P_·(A_{T_W} = 0)` on `W̄`. -/
theorem fkLimit_eq_prob (hd : 2 ≤ d) {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) {q : Euc d} {R : ℝ} (hR : 0 < R)
    (hBD : closedBall q R ⊆ D) {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hg1 : ∀ y ∈ closedBall q R, g y = 1) {x : Euc d} (hx : x ∈ closedBall q R) :
    fkLimit μ D g q R x = (exitNullProb (measurePCAF μ D) (ball q R) x).toReal := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  set X : BrownianPath d → ℝ≥0 := fun ω => measurePCAF μ D (startAt x ω) (pathExitTime (ball q R) (startAt x ω)).toNNReal
  have hAX : AEMeasurable X (euclideanWienerLaw d) := by
    have hcA : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (measurePCAF μ D (startAt x ω)) := by
      filter_upwards [(isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h).pathwise x (hBD hx)] with ω hω
        using hω.2.2.1
    exact aemeasurable_comp_time (measurable_measurePCAF hd1 hD) hcA
      (isStoppingTime_pathExitTime isOpen_ball x).measurable'.ennreal_toNNReal
  have hlim := tendsto_fkLimit hd hD hDb hμ h hR hBD hg hgc hg1 hx
  refine tendsto_nhds_unique hlim ?_
  have hS : NullMeasurableSet {ω | X ω = 0} (euclideanWienerLaw d) := hAX.nullMeasurable (measurableSet_singleton 0)
  have hprob : (exitNullProb (measurePCAF μ D) (ball q R) x).toReal =
      ∫ ω, {ω | X ω = 0}.indicator (fun _ => (1 : ℝ)) ω ∂euclideanWienerLaw d := by
    rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [hprob]
  have heq : ∀ n : ℕ, feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x =
      ∫ ω, Real.exp (-((n : ℝ) * (X ω : ℝ))) ∂euclideanWienerLaw d := fun n =>
    feynmanKacValue_eq_integral_exp hd1 hR hg1 hx _
  simp only [heq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (Real.measurable_exp.comp_aemeasurable ((hAX.coe_nnreal_real.const_mul (n : ℝ)).neg)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Nat.cast_nonneg n) (NNReal.coe_nonneg _)
  · by_cases h0 : X ω = 0
    · rw [indicator_of_mem (show ω ∈ {ω | X ω = 0} from h0)]
      have : (X ω : ℝ) = 0 := by rw [h0]; rfl
      simp only [this, mul_zero, neg_zero, Real.exp_zero]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem (show ω ∉ {ω | X ω = 0} from h0)]
      have hpos : 0 < (X ω : ℝ) := by
        rcases (X ω).coe_nonneg.lt_or_eq with h' | h'
        · exact h'
        · exact absurd (NNReal.coe_eq_zero.1 h'.symm) h0
      have h1 : Tendsto (fun n : ℕ => -((n : ℝ) * (X ω : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
      exact Real.tendsto_exp_atBot.comp h1

/-- A fixed boundary datum `g ≡ 1` on `B̄_R(q)`. -/
noncomputable def boundaryOneFun (q : Euc d) (R : ℝ) : Euc d → ℝ := Classical.choose (exists_boundaryOne q R)

theorem boundaryOneFun_spec (q : Euc d) (R : ℝ) :
    ContDiff ℝ 2 (boundaryOneFun q R) ∧ HasCompactSupport (boundaryOneFun q R) ∧
      ∀ y ∈ closedBall q R, boundaryOneFun q R y = 1 :=
  Classical.choose_spec (exists_boundaryOne q R)

/-- The pieces of `N`: around `z` at scale `ρ = 1/(j+1)`, threshold `c = 1/(k+1)`. -/
def finePiece (μ : Measure (Euc d)) (D : Set (Euc d)) (z : Euc d) (j k : ℕ) : Set (Euc d) :=
  {y | closedBall z (2 * (1 / ((j : ℝ) + 1))) ⊆ D ∧ y ∈ ball z (1 / ((j : ℝ) + 1)) ∧
    1 / ((k : ℝ) + 1) < fkLimit (μ.restrict (closedBall z (1 / ((j : ℝ) + 1)))) D
      (boundaryOneFun z (2 * (1 / ((j : ℝ) + 1)))) z (2 * (1 / ((j : ℝ) + 1))) y}

section Main

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ}
variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
include hd hD hDb hμ h

/-- Each piece is quasi-open. -/
theorem isQuasiOpen_finePiece (z : Euc d) (j k : ℕ) : IsQuasiOpen D (finePiece μ D z j k) := by
  set ρ : ℝ := 1 / ((j : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  by_cases hBD : closedBall z (2 * ρ) ⊆ D
  · obtain ⟨hg, hgc, hg1⟩ := boundaryOneFun_spec z (2 * ρ)
    have hμ' : (μ.restrict (closedBall z ρ)) Dᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_closedBall]
      exact measure_mono_null inter_subset_left hμ
    have hμr : (μ.restrict (closedBall z ρ)) (closedBall z ρ)ᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_closedBall]; simp
    have hq := isQuasiOpen_fkLimit_gt hd hD hDb hμ' (decayCondition_restrict h) (by positivity) hBD hg hgc hg1
      (show ρ < 2 * ρ by linarith) hμr (1 / ((k : ℝ) + 1))
    have hset : finePiece μ D z j k = {x | x ∈ ball z (2 * ρ) ∧ 1 / ((k : ℝ) + 1) <
        fkLimit (μ.restrict (closedBall z ρ)) D (boundaryOneFun z (2 * ρ)) z (2 * ρ) x} ∩ ball z ρ := by
      ext y
      simp only [finePiece, mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨-, hy, hc⟩
        exact ⟨⟨ball_subset_ball (by linarith) hy, hc⟩, hy⟩
      · rintro ⟨⟨-, hc⟩, hy⟩
        exact ⟨hBD, hy, hc⟩
    rw [hset]
    exact hq.inter_isOpen isOpen_ball
  · have : finePiece μ D z j k = ∅ := by
      ext y
      simp only [finePiece, mem_empty_iff_false, iff_false]
      exact fun h' => hBD h'.1
    rw [this]
    exact isQuasiOpen_empty

/-- A point of a piece is a point of `N`. -/
theorem finePiece_subset (z : Euc d) (j k : ℕ) :
    finePiece μ D z j k ⊆ notFullSupportSet D (measurePCAF μ D) := by
  intro y ⟨hBD, hy, hc⟩
  have hd1 : 1 ≤ d := by omega
  set ρ : ℝ := 1 / ((j : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨hg, hgc, hg1⟩ := boundaryOneFun_spec z (2 * ρ)
  have hyD : y ∈ D := hBD (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))
  refine ⟨hyD, fun hfull => ?_⟩
  set μ' := μ.restrict (closedBall z ρ)
  have hμ' : μ' Dᶜ = 0 := by
    rw [Measure.restrict_apply' measurableSet_closedBall]
    exact measure_mono_null inter_subset_left hμ
  have h' : DecayCondition D μ' δ C := decayCondition_restrict h
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  have hyW : y ∈ closedBall z (2 * ρ) := closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)
  have hprob := fkLimit_eq_prob hd hD hDb hμ' h' (by positivity) hBD hg hgc hg1 hyW
  rw [hprob] at hc
  have hpos : 0 < exitNullProb (measurePCAF μ' D) (ball z (2 * ρ)) y := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, ENNReal.toReal_zero] at hc
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  -- but the event `A'_{T_W} = 0` is null under full support
  apply hpos.ne'
  unfold exitNullProb
  rw [← nonpos_iff_eq_zero]
  refine (measure_mono_null_ae ?_ (measure_empty (μ := euclideanWienerLaw d))).le
  have hA' := isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ' h'
  filter_upwards [hfull, (hA'.pathwise y hyD), ae_startAt_zero y,
    ae_pathExitTime_ne_top hd1 isBounded_ball (U := ball z (2 * ρ)) y] with ω hω hpw h0 hfinT
  intro hzero
  change measurePCAF μ' D (startAt y ω) (pathExitTime (ball z (2 * ρ)) (startAt y ω)).toNNReal = 0 at hzero
  -- the exit time from `B_ρ(z)` is positive and at most `T_W`
  set τ := pathExitTime (ball z ρ) (startAt y ω)
  have hτpos : 0 < τ := continuousExitTime_pos_of_mem isOpen_ball (by simpa [h0] using hy)
  have hτW : τ ≤ pathExitTime (ball z (2 * ρ)) (startAt y ω) :=
    continuousExitTime_mono (ball_subset_ball (by linarith)) 0 _
  have hτfin : τ ≠ ⊤ := ne_top_of_le_ne_top hfinT hτW
  set t₀ : ℝ≥0 := τ.toNNReal / 2
  have ht₀pos : 0 < t₀ := by
    have : 0 < τ.toNNReal := ENNReal.toNNReal_pos hτpos.ne' hτfin
    positivity
  have ht₀τ : (t₀ : ℝ≥0∞) < τ := by
    rw [← ENNReal.coe_toNNReal hτfin, ENNReal.coe_lt_coe]
    exact NNReal.half_lt_self (ENNReal.toNNReal_pos hτpos.ne' hτfin).ne'
  have ht₀W : t₀ ≤ (pathExitTime (ball z (2 * ρ)) (startAt y ω)).toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfinT]
    exact ht₀τ.le.trans hτW
  have hA'0 : measurePCAF μ' D (startAt y ω) t₀ = 0 :=
    le_antisymm ((hpw.2.1 ht₀W).trans hzero.le) zero_le
  have hloc := measurePCAF_eq_restrict_closedBall hd1 (μ := μ) (D := D) ht₀τ
  have hA0 : measurePCAF μ D (startAt y ω) t₀ = 0 := by rw [hloc]; exact hA'0
  exact (hω t₀ ht₀pos).ne' hA0

/-- Every point of `N` lies in a piece centred in a dense set. -/
theorem exists_finePiece_of_mem {S : Set (Euc d)} (hSd : Dense S) {y : Euc d}
    (hy : y ∈ notFullSupportSet D (measurePCAF μ D)) :
    ∃ z ∈ S, ∃ j k : ℕ, y ∈ finePiece μ D z j k := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  set A := measurePCAF μ D with hAdef
  have hA := isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h
  have hyD : y ∈ D := hy.1
  have hmono : ∀ᵐ ω ∂euclideanWienerLaw d, Monotone (A (startAt y ω)) := by
    filter_upwards [hA.pathwise y hyD] with ω hω using hω.2.1
  obtain ⟨m, hm⟩ := exists_pos_prob_of_mem_notFullSupportSet hmono hy
  set s : ℝ≥0 := 1 / ((m : ℝ≥0) + 1) with hs
  have hs0 : s ≠ 0 := by rw [hs]; positivity
  set p := euclideanWienerLaw d {ω | A (startAt y ω) s = 0} with hp
  have hp2 : p / 2 ≠ 0 := by simpa using hm.ne'
  have hptop : p ≠ ⊤ := measure_ne_top _ _
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hp2
  have hck : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < p / 2 := by
    refine lt_of_le_of_lt ?_ hk
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div]
    refine ENNReal.inv_le_inv.2 ?_
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact le_self_add
  obtain ⟨j₀, hj₀⟩ := exists_prob_exit_ball_gt_lt hd1 y hs0 (pos_iff_ne_zero.2 hp2)
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD y hyD
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min (1 / ((j₀ : ℝ) + 1)) r / 4 by positivity)
  set ρ : ℝ := 1 / ((j : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 4 * ρ ≤ 1 / ((j₀ : ℝ) + 1) := by
    have := min_le_left (1 / ((j₀ : ℝ) + 1)) r; linarith
  have hρ2 : 4 * ρ ≤ r := by have := min_le_right (1 / ((j₀ : ℝ) + 1)) r; linarith
  obtain ⟨z, hzS, hzy⟩ := hSd.exists_dist_lt y (show 0 < ρ / 2 by positivity)
  refine ⟨z, hzS, j, k, ?_, ?_, ?_⟩
  · intro x hx
    refine hrD (mem_ball.2 ?_)
    calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ < 2 * ρ + ρ := add_lt_add_of_le_of_lt (mem_closedBall.1 hx) (by rw [dist_comm]; linarith)
      _ < r := by linarith
  · rw [mem_ball]; linarith
  · -- the probability estimate
    have hBD : closedBall z (2 * ρ) ⊆ D := by
      intro x hx
      refine hrD (mem_ball.2 ?_)
      calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
        _ < 2 * ρ + ρ := add_lt_add_of_le_of_lt (mem_closedBall.1 hx) (by rw [dist_comm]; linarith)
        _ < r := by linarith
    have hWsub : ball z (2 * ρ) ⊆ ball y (1 / ((j₀ : ℝ) + 1)) := by
      intro x hx
      refine mem_ball.2 ?_
      calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
        _ < 2 * ρ + ρ := add_lt_add (mem_ball.1 hx) (by rw [dist_comm]; linarith)
        _ ≤ 1 / ((j₀ : ℝ) + 1) := by linarith
    have hineq := prob_zero_le_exitNullProb_add hmono hWsub s
    have hgt : p / 2 < exitNullProb A (ball z (2 * ρ)) y := by
      by_contra hle
      push Not at hle
      have hlt := ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (ENNReal.div_ne_top hptop two_ne_zero) hle)
        hle hj₀
      rw [ENNReal.add_halves] at hlt
      exact lt_irrefl _ (lt_of_le_of_lt hineq hlt)
    -- `A' ≤ A` a.s., so `P(A_{T_W} = 0) ≤ P(A'_{T_W} = 0)`
    set μ' := μ.restrict (closedBall z ρ)
    have hle' : exitNullProb A (ball z (2 * ρ)) y ≤ exitNullProb (measurePCAF μ' D) (ball z (2 * ρ)) y := by
      unfold exitNullProb
      refine measure_mono_ae ?_
      filter_upwards [ae_measurePCAF_restrict_le hd hD hDb hμ h (closedBall z ρ) hyD] with ω hω hzero
      change measurePCAF μ D (startAt y ω) (pathExitTime (ball z (2 * ρ)) (startAt y ω)).toNNReal = 0 at hzero
      change measurePCAF μ' D (startAt y ω) (pathExitTime (ball z (2 * ρ)) (startAt y ω)).toNNReal = 0
      exact le_antisymm ((hω _).trans hzero.le) zero_le
    obtain ⟨hg, hgc, hg1⟩ := boundaryOneFun_spec z (2 * ρ)
    have hμ' : μ' Dᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_closedBall]
      exact measure_mono_null inter_subset_left hμ
    have hyW : y ∈ closedBall z (2 * ρ) := by
      rw [mem_closedBall]; linarith [dist_comm y z]
    rw [fkLimit_eq_prob hd hD hDb hμ' (decayCondition_restrict h) (by positivity) hBD hg hgc hg1 hyW]
    have hfin' : exitNullProb (measurePCAF μ' D) (ball z (2 * ρ)) y ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin']
    exact hck.trans (hgt.trans_le hle')

/-- **`N` is a countable union of pieces.** -/
theorem notFullSupportSet_eq_iUnion {S : Set (Euc d)} (hSd : Dense S) :
    notFullSupportSet D (measurePCAF μ D) = ⋃ (i : S × ℕ × ℕ), finePiece μ D (i.1 : Euc d) i.2.1 i.2.2 := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hzS, j, k, hjk⟩ := exists_finePiece_of_mem hd hD hDb hμ h hSd hy
    exact mem_iUnion.2 ⟨(⟨z, hzS⟩, j, k), hjk⟩
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact finePiece_subset hd hD hDb hμ h _ _ _ hi

/-- **The complement of the fine support of the PCAF is quasi-open** ([FOT11] Theorem 5.1.5, the half used by B1). -/
theorem isQuasiOpen_notFullSupportSet : IsQuasiOpen D (notFullSupportSet D (measurePCAF μ D)) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Euc d)
  have : Countable S := hSc.to_subtype
  rw [notFullSupportSet_eq_iUnion hd hD hDb hμ h hSd]
  exact IsQuasiOpen.iUnion_countable fun i => isQuasiOpen_finePiece hd hD hDb hμ h _ _ _

end Main

end ParameterizedWalk
