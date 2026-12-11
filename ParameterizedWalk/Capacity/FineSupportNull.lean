import ParameterizedWalk.Capacity.Caccioppoli
import ParameterizedWalk.Brownian.FeynmanKacCorollaries
import ParameterizedWalk.Capacity.MarkovUpgrade
import BouRabeeGwynne.BrownianNestedExit

/-!
# The PCAF of `µ` charges `µ`-almost every point immediately (step (Z) of bridge B1; packet PW2-C1)

For `µ` with the decay condition on a bounded open `D` and `A = measurePCAF µ D`, let
`N = {y ∈ D : ¬ (P_y-a.s. A_t > 0 for all t > 0)}` (the complement of the fine support of `A`). This file proves
**`µ(N) = 0`** (`measure_notFullSupportSet_eq_zero`), the half "the fine support carries the Revuz measure" of
[FOT11] Theorem 5.1.5, without fine topology:

* on a ball `W` with `W̄ ⊆ D`, the Feynman–Kac function `u_λ(y) = E_y[e^{-λ A_{T_W}}]` (`feynmanKacValue` with a boundary
  datum `g ≡ 1` near `W̄`) is `C¹` in `W`, takes values in `[0, 1]` and solves `-Δu + λuµ = 0` weakly
  (`feynmanKacValue_weak_C1`); `u_λ(y) ≥ P_y(A_{T_W} = 0)` (`exitNullProb_le_feynmanKacValue`);
* the Caccioppoli mass bound `λ ∫ u_λ χ² dµ ≤ 4 ∫ |∇χ|²` gives `µ({y ∈ K : P_y(A_{T_W} = 0) > c}) ≤ 4‖∇χ‖²/(λc) → 0`
  (`measure_exitNullProb_gt_eq_zero`);
* `N` is covered by countably many such sets (small balls, exit times of small balls are small).
-/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `P_y(A_{T_W} = 0)`: the probability that the additive functional has not charged before the exit from `W`. -/
noncomputable def exitNullProb (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (y : Euc d) : ℝ≥0∞ :=
  euclideanWienerLaw d {ω | A (startAt y ω) (pathExitTime W (startAt y ω)).toNNReal = 0}

/-- A boundary datum `g ∈ C²_c` equal to `1` on a closed ball. -/
theorem exists_boundaryOne (q : Euc d) (R : ℝ) :
    ∃ g : Euc d → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ ∀ y ∈ closedBall q R, g y = 1 := by
  obtain ⟨χ, V, hχ, hχc, -, -, hKV, hχ1⟩ :=
    exists_cutoff_eq_one (isCompact_closedBall q R) isOpen_univ (subset_univ _)
  exact ⟨χ, hχ.of_le (by simp), hχc, fun y hy => by simpa using hχ1 (hKV hy)⟩

section FK

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C lam : ℝ} {q : Euc d} {R : ℝ} {g : Euc d → ℝ}

/-- With `g ≡ 1` on `W̄`, the Feynman–Kac value is `E_y[e^{-λ A_{T_W}}]` on `W̄`. -/
theorem feynmanKacValue_eq_integral_exp (hd : 1 ≤ d) (hR : 0 < R) (hg1 : ∀ y ∈ closedBall q R, g y = 1)
    {y : Euc d} (hy : y ∈ closedBall q R) (A : BrownianPath d → ℝ≥0 → ℝ≥0) :
    feynmanKacValue A lam g (ball q R) y =
      ∫ ω, Real.exp (-(lam * (A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal : ℝ)))
        ∂euclideanWienerLaw d := by
  refine integral_congr_ae ?_
  filter_upwards [ae_exit_mem_closedBall hd hR hy] with ω hω
  rw [hg1 _ hω, one_mul]

theorem feynmanKacValue_mem_Icc (hd : 1 ≤ d) (hR : 0 < R) (hg1 : ∀ y ∈ closedBall q R, g y = 1)
    (hlam : 0 ≤ lam) {y : Euc d} (hy : y ∈ closedBall q R) (A : BrownianPath d → ℝ≥0 → ℝ≥0) :
    0 ≤ feynmanKacValue A lam g (ball q R) y ∧ feynmanKacValue A lam g (ball q R) y ≤ 1 := by
  rw [feynmanKacValue_eq_integral_exp hd hR hg1 hy]
  refine ⟨integral_nonneg fun ω => (Real.exp_pos _).le, ?_⟩
  have hle : ∀ ω : BrownianPath d,
      Real.exp (-(lam * (A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal : ℝ))) ≤ 1 := by
    intro ω
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hlam (NNReal.coe_nonneg _)
  calc ∫ ω, Real.exp (-(lam * (A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal : ℝ)))
        ∂euclideanWienerLaw d ≤ ∫ _ω, (1 : ℝ) ∂euclideanWienerLaw d :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le) (integrable_const 1)
          (Eventually.of_forall hle)
    _ = 1 := by simp

/-- `P_y(A_{T_W} = 0) ≤ u_λ(y)`. -/
theorem exitNullProb_le_feynmanKacValue (hd : 1 ≤ d) (hR : 0 < R) (hg1 : ∀ y ∈ closedBall q R, g y = 1)
    (hlam : 0 ≤ lam) {y : Euc d} (hy : y ∈ closedBall q R) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hAX : AEMeasurable (fun ω => A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal)
      (euclideanWienerLaw d)) :
    exitNullProb A (ball q R) y ≤ ENNReal.ofReal (feynmanKacValue A lam g (ball q R) y) := by
  rw [feynmanKacValue_eq_integral_exp hd hR hg1 hy]
  set X : BrownianPath d → ℝ≥0 := fun ω => A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal
  have hS : NullMeasurableSet {ω | X ω = 0} (euclideanWienerLaw d) :=
    hAX.nullMeasurable (measurableSet_singleton 0)
  have hint : Integrable (fun ω => Real.exp (-(lam * (X ω : ℝ)))) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (Real.measurable_exp.comp_aemeasurable
        ((hAX.coe_nnreal_real.const_mul lam).neg)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hlam (NNReal.coe_nonneg _)
  unfold exitNullProb
  rw [← lintegral_indicator_one₀ hS, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ {ω | X ω = 0}
  · rw [indicator_of_mem hω, Pi.one_apply]
    have : (X ω : ℝ) = 0 := by rw [show X ω = 0 from hω]; rfl
    rw [this, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  · rw [indicator_of_notMem hω]
    exact zero_le

end FK

section Mass

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C lam : ℝ} {q : Euc d} {R : ℝ} {g : Euc d → ℝ}
variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
  (hR : 0 < R) (hBD : closedBall q R ⊆ D) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
include hd hD hDb hμ h hR hBD hg hgc

/-- The Feynman–Kac equation `∫_W ∇u·∇ψ + λ ∫ uψ dµ = 0`, for every `ψ ∈ C¹_c(W)`. -/
theorem feynmanKacValue_weak_C1 (hlam : 0 ≤ lam) :
    ∀ ψ : Euc d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball q R →
      (∫ x in ball q R, ⟪gradient (feynmanKacValue (measurePCAF μ D) lam g (ball q R)) x, gradient ψ x⟫_ℝ) +
        lam * ∫ x, feynmanKacValue (measurePCAF μ D) lam g (ball q R) x * ψ x ∂μ = 0 := by
  intro ψ hψ hψc hψB
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  have hweak := isWeakSolution_feynmanKacValue hd hD hDb hμ h hlam hR hBD hg hgc
  have hreg := isC1HolderOn_feynmanKacValue hd hD hDb hμ h hlam hR hBD hg hgc (δ' := max δ (1 / 2))
    (lt_max_of_lt_right (by norm_num)) (max_lt h.2.1 (by norm_num)) (le_max_left _ _)
  have hfin' : ∀ K ⊆ ball q R, IsCompact K → (ENNReal.ofReal lam • μ) K < ⊤ := fun K _ _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ K)
  have hzero : ∀ K ⊆ ball q R, IsCompact K → (0 : Measure (Euc d)) K < ⊤ := fun K _ _ => by simp
  have := hweak.of_contDiff_one isOpen_ball hreg.1 hfin' hzero hzero hψ hψc hψB
  rw [integral_smul_measure, ENNReal.toReal_ofReal hlam, smul_eq_mul] at this
  simpa using this

/-- **The set where the PCAF does not charge before leaving a ball is `µ`-null**, on every compact `K ⊆ W`:
`µ({y ∈ K : c < P_y(A_{T_W} = 0)}) = 0` for every `c > 0`. -/
theorem measure_exitNullProb_gt_eq_zero (hg1 : ∀ y ∈ closedBall q R, g y = 1) {K : Set (Euc d)}
    (hK : IsCompact K) (hKB : K ⊆ ball q R) {c : ℝ} (hc : 0 < c) :
    μ {y | y ∈ K ∧ ENNReal.ofReal c < exitNullProb (measurePCAF μ D) (ball q R) y} = 0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  obtain ⟨χ, V, hχ, hχc, hχB, -, hKV, hχ1⟩ := exists_cutoff_eq_one hK isOpen_ball hKB
  set Q := ∫ x, ‖gradient χ x‖ ^ 2
  set E := {y | y ∈ K ∧ ENNReal.ofReal c < exitNullProb (measurePCAF μ D) (ball q R) y}
  -- the bound for each `λ = n + 1`
  have hbound : ∀ n : ℕ, μ E ≤ ENNReal.ofReal (4 * Q / (((n : ℝ) + 1) * c)) := by
    intro n
    set lam : ℝ := (n : ℝ) + 1 with hlamdef
    have hlam : 0 < lam := by positivity
    set u := feynmanKacValue (measurePCAF μ D) lam g (ball q R)
    have huc : Continuous u := continuous_feynmanKacValue hd hD hDb hμ h hlam.le hR hBD hg hgc
    have hreg := isC1HolderOn_feynmanKacValue hd hD hDb hμ h hlam.le hR hBD hg hgc (δ' := max δ (1 / 2))
      (lt_max_of_lt_right (by norm_num)) (max_lt h.2.1 (by norm_num)) (le_max_left _ _)
    have hIcc : ∀ x ∈ ball q R, 0 ≤ u x ∧ u x ≤ 1 := fun x hx =>
      feynmanKacValue_mem_Icc hd1 hR hg1 hlam.le (ball_subset_closedBall hx) _
    have hmass := caccioppoli_mass (μ := μ) isOpen_ball hreg.1 (fun x hx => (hIcc x hx).1)
      (fun x hx => (hIcc x hx).2) hlam.le (feynmanKacValue_weak_C1 hd hD hDb hμ h hR hBD hg hgc hlam.le)
      hχ hχc hχB
    -- `E ⊆ {c ≤ u χ²}`
    set f : Euc d → ℝ := fun x => u x * χ x ^ 2
    have hf0 : ∀ x, 0 ≤ f x := by
      intro x
      by_cases hx : x ∈ ball q R
      · exact mul_nonneg (hIcc x hx).1 (sq_nonneg _)
      · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx (hχB hmem)
        simp [f, this]
    have hfc : Continuous f := huc.mul (hχ.continuous.pow 2)
    have hfi : Integrable f μ := by
      have hfcs : HasCompactSupport f := hχc.mono' fun x hx => by
        refine subset_tsupport _ ?_
        intro h0
        exact hx (by simp [f, h0])
      obtain ⟨M, hM⟩ := hfc.bounded_above_of_compact_support hfcs
      exact Integrable.of_bound (C := M) hfc.aestronglyMeasurable (Eventually.of_forall fun x => hM x)
    have hEsub : E ⊆ {x | c ≤ f x} := by
      rintro y ⟨hyK, hy⟩
      have hyB := hKB hyK
      have hχy : χ y = 1 := hχ1 (hKV hyK)
      have hAX : AEMeasurable (fun ω => measurePCAF μ D (startAt y ω)
          (pathExitTime (ball q R) (startAt y ω)).toNNReal) (euclideanWienerLaw d) := by
        have hcA : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (measurePCAF μ D (startAt y ω)) := by
          filter_upwards [(isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h).pathwise y
            (hBD (ball_subset_closedBall hyB))] with ω hω using hω.2.2.1
        exact aemeasurable_comp_time (measurable_measurePCAF hd1 hD) hcA
          (isStoppingTime_pathExitTime isOpen_ball y).measurable'.ennreal_toNNReal
      have hle := exitNullProb_le_feynmanKacValue (lam := lam) hd1 hR hg1 hlam.le (ball_subset_closedBall hyB) hAX
      have hlt : ENNReal.ofReal c < ENNReal.ofReal (u y) := lt_of_lt_of_le hy hle
      have hcu : c < u y := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).1 hlt
      show c ≤ f y
      simp only [f, hχy, one_pow, mul_one]
      exact hcu.le
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf0) hfi c
    have hreal : μ.real {x | c ≤ f x} ≤ 4 * Q / (lam * c) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : lam * (c * μ.real {x | c ≤ f x}) ≤ lam * ∫ x, f x ∂μ :=
        mul_le_mul_of_nonneg_left hmarkov hlam.le
      have h2 : lam * ∫ x, f x ∂μ ≤ 4 * Q := hmass
      nlinarith
    calc μ E ≤ μ {x | c ≤ f x} := measure_mono hEsub
      _ = ENNReal.ofReal (μ.real {x | c ≤ f x}) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (4 * Q / (((n : ℝ) + 1) * c)) := ENNReal.ofReal_le_ofReal hreal
  -- let `n → ∞`
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (4 * Q / (((n : ℝ) + 1) * c))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 * Q / c * (1 / ((n : ℝ) + 1))) atTop (𝓝 (4 * Q / c * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ENNReal.tendsto_ofReal h1
    rw [mul_zero, ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    congr 1
    field_simp
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

end Mass

/-! ### Small balls and the covering of `N` -/

/-- The complement of the fine support of `A`: starting points from which `A` is not a.s. positive at all positive
times. `HasFullSupport D A` says exactly that this set is empty. -/
def notFullSupportSet (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Set (Euc d) :=
  {y | y ∈ D ∧ ¬ ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t → 0 < A (startAt y ω) t}

theorem hasFullSupport_iff_notFullSupportSet_eq_empty {D : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} :
    HasFullSupport D A ↔ notFullSupportSet D A = ∅ := by
  constructor
  · intro h
    ext y
    simp only [notFullSupportSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    exact h y
  · intro h y hy
    by_contra hne
    have : y ∈ notFullSupportSet D A := ⟨hy, hne⟩
    rw [h] at this
    exact this

/-- At a point of `N`, the functional vanishes up to some time `1/(m+1)` with positive probability. -/
theorem exists_pos_prob_of_mem_notFullSupportSet {D : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} {y : Euc d}
    (hmono : ∀ᵐ ω ∂euclideanWienerLaw d, Monotone (A (startAt y ω))) (hy : y ∈ notFullSupportSet D A) :
    ∃ m : ℕ, 0 < euclideanWienerLaw d {ω | A (startAt y ω) (1 / ((m : ℝ≥0) + 1)) = 0} := by
  by_contra hcon
  push Not at hcon
  apply hy.2
  have hall : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ m : ℕ, A (startAt y ω) (1 / ((m : ℝ≥0) + 1)) ≠ 0 := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    simpa using nonpos_iff_eq_zero.1 (hcon m)
  filter_upwards [hall, hmono] with ω hω hm t ht
  obtain ⟨m, hmt⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t from ht)
  have hle : (1 / ((m : ℝ≥0) + 1)) ≤ t := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hmt.le
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hω m)) (hm hle)

/-- `P_y(A_s = 0) ≤ P_y(A_{T_W} = 0) + P_y(s < T_{B(y,ρ)})` for `W ⊆ B(y, ρ)`. -/
theorem prob_zero_le_exitNullProb_add {A : BrownianPath d → ℝ≥0 → ℝ≥0} {y : Euc d}
    (hmono : ∀ᵐ ω ∂euclideanWienerLaw d, Monotone (A (startAt y ω))) {W : Set (Euc d)} {ρ : ℝ}
    (hW : W ⊆ ball y ρ) (s : ℝ≥0) :
    euclideanWienerLaw d {ω | A (startAt y ω) s = 0} ≤
      exitNullProb A W y + euclideanWienerLaw d {ω | (s : ℝ≥0∞) < pathExitTime (ball y ρ) (startAt y ω)} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hmono] with ω hm hω
  change A (startAt y ω) s = 0 at hω
  change A (startAt y ω) (pathExitTime W (startAt y ω)).toNNReal = 0 ∨
    (s : ℝ≥0∞) < pathExitTime (ball y ρ) (startAt y ω)
  by_cases hT : pathExitTime W (startAt y ω) ≤ (s : ℝ≥0∞)
  · left
    have hfin : pathExitTime W (startAt y ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hT
    have hle : (pathExitTime W (startAt y ω)).toNNReal ≤ s := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
      exact hT
    exact le_antisymm ((hm hle).trans hω.le) zero_le
  · right
    push Not at hT
    exact lt_of_lt_of_le hT (continuousExitTime_mono hW 0 _)

/-- `P_y(s < T_{B(y,ρ)}) ≤ P(W_{2s} ∈ B(0, ρ))`. -/
theorem prob_exit_ball_gt_le (y : Euc d) (s : ℝ≥0) (ρ : ℝ) :
    euclideanWienerLaw d {ω | (s : ℝ≥0∞) < pathExitTime (ball y ρ) (startAt y ω)} ≤
      euclideanWienerLaw d {ω : BrownianPath d | ω (2 * s) ∈ ball (0 : Euc d) ρ} := by
  refine measure_mono fun ω hω => ?_
  have hmem := mem_of_lt_pathExitTime hω
  simp only [startAt_apply, mem_ball, dist_self_add_left] at hmem
  simpa [mem_ball, dist_zero_right] using hmem

/-- Exit times of small balls are small: for `s > 0`, `P_y(s < T_{B(y,ρ)}) → 0` as `ρ → 0`. -/
theorem exists_prob_exit_ball_gt_lt (hd : 1 ≤ d) (y : Euc d) {s : ℝ≥0} (hs : s ≠ 0) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ j : ℕ, euclideanWienerLaw d {ω | (s : ℝ≥0∞) < pathExitTime (ball y (1 / ((j : ℝ) + 1))) (startAt y ω)} < η := by
  set E : ℕ → Set (BrownianPath d) := fun j => {ω | ω (2 * s) ∈ ball (0 : Euc d) (1 / ((j : ℝ) + 1))}
  have hm : Measurable fun ω : BrownianPath d => ω (2 * s) := (continuous_eval_const (2 * s)).measurable
  have hEm : ∀ j, MeasurableSet (E j) := fun j => hm measurableSet_ball
  have hanti : Antitone E := by
    intro i j hij ω hω
    simp only [E, Set.mem_ofPred_eq, mem_ball] at hω ⊢
    refine lt_of_lt_of_le hω ?_
    gcongr
  have hinter : (⋂ j, E j) = {ω | ω (2 * s) = 0} := by
    ext ω
    simp only [E, mem_iInter, Set.mem_ofPred_eq, mem_ball, dist_zero_right]
    constructor
    · intro h
      by_contra hne
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
      exact (lt_irrefl _ ((h j).trans hj))
    · intro h j
      rw [h, norm_zero]
      positivity
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
  have hzero : euclideanWienerLaw d {ω : BrownianPath d | ω (2 * s) = 0} = 0 := by
    have hac := map_add_eval_absolutelyContinuous (0 : Euc d) h2s
    have hpt : (volume : Measure (Euc d)) {0} = 0 := by
      have : Nontrivial (Euc d) := by
        have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
        infer_instance
      exact measure_singleton 0
    have hm0 : Measurable fun ω : BrownianPath d => (0 : Euc d) + ω (2 * s) :=
      (continuous_const.add (continuous_eval_const (2 * s))).measurable
    have := hac hpt
    rw [Measure.map_apply hm0 (measurableSet_singleton 0)] at this
    have hset : ((fun ω : BrownianPath d => (0 : Euc d) + ω (2 * s)) ⁻¹' {0}) = {ω | ω (2 * s) = 0} := by
      ext ω; simp
    rwa [hset] at this
  have hlim : Tendsto (fun j => euclideanWienerLaw d (E j)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := euclideanWienerLaw d) (fun j => (hEm j).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    rwa [hinter, hzero] at this
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  exact ⟨j, lt_of_le_of_lt (prob_exit_ball_gt_le y s _) hj⟩

/-! ### `µ(N) = 0` -/

section Main

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ}

/-- **The fine support of the PCAF carries `µ`** ([FOT11] Theorem 5.1.5, the half used by bridge B1): the set `N` of
starting points from which `A = measurePCAF µ D` is not a.s. positive at all positive times is `µ`-null. -/
theorem measure_notFullSupportSet_eq_zero (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) : μ (notFullSupportSet D (measurePCAF μ D)) = 0 := by
  have hd1 : 1 ≤ d := by omega
  set A := measurePCAF μ D with hAdef
  have hA := isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Euc d)
  have : Countable S := hSc.to_subtype
  set Z : S × ℕ × ℕ → Set (Euc d) := fun i =>
    {y | closedBall (i.1 : Euc d) (1 / ((i.2.1 : ℝ) + 1)) ⊆ D ∧
      y ∈ closedBall (i.1 : Euc d) (1 / (2 * ((i.2.1 : ℝ) + 1))) ∧
        ENNReal.ofReal (1 / ((i.2.2 : ℝ) + 1)) < exitNullProb A (ball (i.1 : Euc d) (1 / ((i.2.1 : ℝ) + 1))) y}
    with hZdef
  have hZ0 : ∀ i, μ (Z i) = 0 := by
    intro i
    by_cases hBD : closedBall (i.1 : Euc d) (1 / ((i.2.1 : ℝ) + 1)) ⊆ D
    · obtain ⟨g, hg, hgc, hg1⟩ := exists_boundaryOne (i.1 : Euc d) (1 / ((i.2.1 : ℝ) + 1))
      have hpos : (0 : ℝ) < (i.2.1 : ℝ) + 1 := by positivity
      have hR : (0 : ℝ) < 1 / ((i.2.1 : ℝ) + 1) := by positivity
      have hc : (0 : ℝ) < 1 / ((i.2.2 : ℝ) + 1) := by positivity
      have hsub : closedBall (i.1 : Euc d) (1 / (2 * ((i.2.1 : ℝ) + 1))) ⊆ ball (i.1 : Euc d) (1 / ((i.2.1 : ℝ) + 1)) := by
        refine closedBall_subset_ball ?_
        rw [div_lt_div_iff_of_pos_left one_pos (by positivity) hpos]
        linarith
      have hnull := measure_exitNullProb_gt_eq_zero hd hD hDb hμ h hR hBD hg hgc hg1
        (isCompact_closedBall _ _) hsub hc
      refine measure_mono_null ?_ hnull
      intro y hy
      exact ⟨hy.2.1, hy.2.2⟩
    · exact measure_mono_null (fun y hy => absurd hy.1 hBD) measure_empty
  refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null hZ0)
  have hyD : y ∈ D := hy.1
  have hmono : ∀ᵐ ω ∂euclideanWienerLaw d, Monotone (A (startAt y ω)) := by
    filter_upwards [hA.pathwise y hyD] with ω hω using hω.2.1
  obtain ⟨m, hm⟩ := exists_pos_prob_of_mem_notFullSupportSet hmono hy
  set s : ℝ≥0 := 1 / ((m : ℝ≥0) + 1) with hs
  have hs0 : s ≠ 0 := by rw [hs]; positivity
  set p := euclideanWienerLaw d {ω | A (startAt y ω) s = 0} with hp
  have hp2 : p / 2 ≠ 0 := by simpa using hm.ne'
  have hptop : p ≠ ⊤ := measure_ne_top _ _
  -- the threshold `c = 1/(k+1) < p/2`
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hp2
  have hck : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < p / 2 := by
    refine lt_of_le_of_lt ?_ hk
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div]
    refine ENNReal.inv_le_inv.2 ?_
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact le_self_add
  -- a small ball around `y` from which the exit after time `s` is unlikely
  obtain ⟨j₀, hj₀⟩ := exists_prob_exit_ball_gt_lt hd1 y hs0 (pos_iff_ne_zero.2 hp2)
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD y hyD
  set ε := min (1 / ((j₀ : ℝ) + 1)) (r / 2) / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε0
  set a : ℝ := 1 / ((j : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : 2 * a ≤ 1 / ((j₀ : ℝ) + 1) := by
    have := min_le_left (1 / ((j₀ : ℝ) + 1)) (r / 2)
    linarith
  have ha2 : 2 * a ≤ r / 2 := by
    have := min_le_right (1 / ((j₀ : ℝ) + 1)) (r / 2)
    linarith
  obtain ⟨z, hzS, hzy⟩ := hSd.exists_dist_lt y (show 0 < a / 2 by positivity)
  -- the ball `W = B(z, a)`
  have hBD : closedBall z a ⊆ D := by
    intro x hx
    refine hrD (mem_ball.2 ?_)
    calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ < a + a / 2 := add_lt_add_of_le_of_lt (mem_closedBall.1 hx) (by rwa [dist_comm])
      _ < r := by linarith
  have hWsub : ball z a ⊆ ball y (1 / ((j₀ : ℝ) + 1)) := by
    intro x hx
    refine mem_ball.2 ?_
    calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ < a + a / 2 := add_lt_add (mem_ball.1 hx) (by rwa [dist_comm])
      _ ≤ 1 / ((j₀ : ℝ) + 1) := by linarith
  have hyK : y ∈ closedBall z (1 / (2 * ((j : ℝ) + 1))) := by
    rw [mem_closedBall]
    have : 1 / (2 * ((j : ℝ) + 1)) = a / 2 := by rw [ha]; field_simp
    rw [this]
    exact hzy.le
  -- `P_y(A_{T_W} = 0) > p/2 > c`
  have hineq := prob_zero_le_exitNullProb_add hmono hWsub s
  have hgt : p / 2 < exitNullProb A (ball z a) y := by
    by_contra hle
    push Not at hle
    have hlt : exitNullProb A (ball z a) y +
        euclideanWienerLaw d {ω | (s : ℝ≥0∞) < pathExitTime (ball y (1 / ((j₀ : ℝ) + 1))) (startAt y ω)} <
          p / 2 + p / 2 :=
      ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (ENNReal.div_ne_top hptop two_ne_zero) hle) hle hj₀
    rw [ENNReal.add_halves] at hlt
    exact (lt_irrefl _ (lt_of_le_of_lt hineq hlt))
  exact mem_iUnion.2 ⟨(⟨z, hzS⟩, j, k), hBD, hyK, hck.trans hgt⟩

end Main

end ParameterizedWalk
