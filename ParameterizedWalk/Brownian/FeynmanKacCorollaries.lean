import ParameterizedWalk.Brownian.FeynmanKacLimit
import ParameterizedWalk.Joint.LaplaceLaws
import Mathlib.Topology.UniformSpace.Dini

/-!
# Corollaries of Feynman–Kac on balls

Blueprint W5, Corollaries 9.12, 9.13; inputs (C3), (C4), (C5) of W4. For a PCAF `A` of `μ` on `D` and `B = B_R(q)`, `B̄ ⊆ D`:

* `exists_lintegral_exit_le`: (C3), `sup_z E_z[A_{τ_W}] < ∞`;
* `exists_measure_exit_le`: (C5), Corollary 9.13, `lim_{r → 0} sup_{z ∈ K} P_z[A_T ≤ r] = 0` for compact `K ⊂ B` (under full support);
* `pcafExitLaw`, `tendsto_levyProkhorovEDist_exitLaw`: (C4), Corollary 9.12, the law of `(B_T, A_T)` is weakly continuous in the start.

Corollary 9.13 is proved from the exponentials `z ↦ E_z[e^{-n A_T}]` and Dini's theorem, not through Corollary 9.12.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Moment

variable {D W : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- **(C3)**: `sup_{z ∈ D} E_z[A_{τ_W}] < ∞`, for `W ⊆ D` open (Paper Lemmas 9.3, 9.9). -/
theorem exists_lintegral_exit_le (hd : 2 ≤ d) (hDb : Bornology.IsBounded D) (h : DecayCondition D μ δ C)
    (hA : IsRevuzPCAF D μ A) (hW : IsOpen W) (hWD : W ⊆ D) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ z ∈ D,
      ∫⁻ ω, (A (startAt z ω) (pathExitTime W (startAt z ω)).toNNReal : ℝ≥0∞) ∂euclideanWienerLaw d ≤ K := by
  have hd1 : 1 ≤ d := by omega
  have hWb : Bornology.IsBounded W := hDb.subset hWD
  obtain ⟨K, hK, hv⟩ := exists_greenPotential_le_of_subset hd hW hWb hWD h
  refine ⟨K, hK, fun z hz => ?_⟩
  by_cases hzW : z ∈ W
  · have heq : ∫⁻ ω, (A (startAt z ω) (pathExitTime W (startAt z ω)).toNNReal : ℝ≥0∞) ∂euclideanWienerLaw d =
        greenPotential W μ z := by
      rw [greenPotential, ← hA.revuz W hW hWD _ (isGreenFunction_domainGreen hd hW hWb) z hzW, brownianLIntegral]
      refine lintegral_congr_ae ?_
      filter_upwards [hA.pathwise z hz, ae_pathExitTime_ne_top hd1 hWb z] with ω hω hfin
      exact (valueUpTo_of_monotone hω.2.1 hfin).symm
    rw [heq]
    exact hv z hzW
  · have hzero : ∫⁻ ω, (A (startAt z ω) (pathExitTime W (startAt z ω)).toNNReal : ℝ≥0∞) ∂euclideanWienerLaw d = 0 := by
      rw [lintegral_eq_zero_iff']
      · filter_upwards [hA.pathwise z hz, ae_startAt_zero z] with ω hω h0
        have hτ : pathExitTime W (startAt z ω) = 0 :=
          pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hzW)
        simp [hτ, hω.1]
      · refine (aemeasurable_comp_time hA.measurable ?_ ?_).coe_nnreal_ennreal
        · filter_upwards [hA.pathwise z hz] with ω hω using hω.2.2.1
        · exact (isStoppingTime_pathExitTime hW z).measurable'.ennreal_toNNReal
    rw [hzero]
    exact zero_le

end Moment

/-- From the closed ball, `B_T` stays in the closed ball. -/
lemma ae_exit_mem_closedBall (hd : 1 ≤ d) {q z : Euc d} {R : ℝ} (hR : 0 < R) (hz : z ∈ closedBall q R) :
    ∀ᵐ ω ∂euclideanWienerLaw d, startAt z ω (pathExitTime (ball q R) (startAt z ω)).toNNReal ∈ closedBall q R := by
  have := nontrivial_euc hd
  by_cases hzB : z ∈ ball q R
  · filter_upwards [ae_startAt_exit_mem_frontier hd (isOpen_ball (x := q) (ε := R)) isBounded_ball hzB] with ω hω
    rw [frontier_ball q hR.ne'] at hω
    exact sphere_subset_closedBall hω
  · filter_upwards [ae_startAt_zero z] with ω h0
    have hτ : pathExitTime (ball q R) (startAt z ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hzB)
    simp only [hτ, ENNReal.toNNReal_zero, h0]
    exact hz

/-- `μ_{W,z}`: the law of `(B_τ, A_τ)` under `P_z`, `τ = τ_W` (input (C4) of W4). -/
noncomputable def pcafExitLaw (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (z : Euc d) : Measure (Euc d × ℝ≥0) :=
  (euclideanWienerLaw d).map fun ω =>
    (startAt z ω (pathExitTime W (startAt z ω)).toNNReal, A (startAt z ω) (pathExitTime W (startAt z ω)).toNNReal)

section Ball

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C R : ℝ} {q : Euc d} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
  (hR : 0 < R) (hBD : closedBall q R ⊆ D) (hA : IsRevuzPCAF D μ A)
include hd hD hDb hμ h hR hBD hA

/-- `z ↦ E_z[g(B_T) e^{-c A_T}]` is continuous on the closed ball, for any PCAF `A`. -/
theorem continuousOn_feynmanKacValue_of_isRevuzPCAF {c : ℝ} (hc : 0 ≤ c) {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) : ContinuousOn (feynmanKacValue A c g (ball q R)) (closedBall q R) :=
  (continuousOn_feynmanKacValue hd hD hDb hμ h hc hR hBD hg hgc).congr fun _ hz =>
    feynmanKacValue_eq_of_isRevuzPCAF hd hD hDb hμ h hA (hBD hz)

/-- **(C5), Paper Corollary 9.13**: for a PCAF with full support and compact `K` in the ball,
`lim_{r → 0} sup_{z ∈ K} P_z[A_T ≤ r] = 0`. -/
theorem exists_measure_exit_le (hf : HasFullSupport D A) {K : Set (Euc d)} (hK : IsCompact K) (hKB : K ⊆ ball q R)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, euclideanWienerLaw d
      {ω | (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ) ≤ r} ≤ ENNReal.ofReal η := by
  have hd1 : 1 ≤ d := by omega
  have hcl : IsCompact (closedBall q R) := isCompact_closedBall q R
  obtain ⟨g, hg, hgc, hgeq⟩ := exists_compactSupport_eq_on_closure (K := closedBall q R) (W := univ) (φ := fun _ => (1 : ℝ))
    hcl isOpen_univ (subset_univ _) contDiffOn_const
  have hg1 : ∀ y ∈ closedBall q R, g y = 1 := fun y hy => (hgeq y hy).1
  have hτm : ∀ z, Measurable fun ω => (pathExitTime (ball q R) (startAt z ω)).toNNReal := fun z =>
    (isStoppingTime_pathExitTime isOpen_ball z).measurable'.ennreal_toNNReal
  have hAm : ∀ z ∈ D, AEMeasurable (fun ω => A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal)
      (euclideanWienerLaw d) := fun z hz => aemeasurable_comp_time hA.measurable
    (by filter_upwards [hA.pathwise z hz] with ω hω using hω.2.2.1) (hτm z)
  -- the exponentials
  set v : ℕ → Euc d → ℝ := fun n z => feynmanKacValue A n g (ball q R) z with hv
  have hexpr : ∀ n z, z ∈ closedBall q R → v n z =
      ∫ ω, Real.exp (-((n : ℝ) * (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ)))
        ∂euclideanWienerLaw d := by
    intro n z hz
    refine integral_congr_ae ?_
    filter_upwards [ae_exit_mem_closedBall hd1 hR hz] with ω hω
    rw [hg1 _ hω, one_mul]
  have hIm : ∀ (n : ℕ) z, z ∈ D → AEStronglyMeasurable (fun ω => Real.exp (-((n : ℝ) *
      (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ)))) (euclideanWienerLaw d) := fun n z hz =>
    (Real.measurable_exp.comp_aemeasurable (((hAm z hz).coe_nnreal_real.const_mul (n : ℝ)).neg)).aestronglyMeasurable
  have hle1 : ∀ (n : ℕ) (a : ℝ≥0), ‖Real.exp (-((n : ℝ) * (a : ℝ)))‖ ≤ 1 := fun n a => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hIi : ∀ (n : ℕ) z, z ∈ D → Integrable (fun ω => Real.exp (-((n : ℝ) *
      (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ)))) (euclideanWienerLaw d) :=
    fun n z hz => Integrable.of_bound (C := 1) (hIm n z hz) (Eventually.of_forall fun ω => hle1 n _)
  -- Dini
  have hcont : ∀ n, ContinuousOn (v n) K := fun n =>
    (continuousOn_feynmanKacValue_of_isRevuzPCAF hd hD hDb hμ h hR hBD hA (Nat.cast_nonneg n) hg hgc).mono
      (hKB.trans ball_subset_closedBall)
  have hanti : ∀ z ∈ K, Antitone fun n => v n z := by
    intro z hz m n hmn
    have hzc : z ∈ closedBall q R := ball_subset_closedBall (hKB hz)
    have hzD := hBD hzc
    simp only
    rw [hexpr m z hzc, hexpr n z hzc]
    refine integral_mono (hIi n z hzD) (hIi m z hzD) fun ω => ?_
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact mul_le_mul_of_nonneg_right this (NNReal.coe_nonneg _)
  have hlim : ∀ z ∈ K, Tendsto (fun n => v n z) atTop (𝓝 0) := by
    intro z hz
    have hzB := hKB hz
    have hzc : z ∈ closedBall q R := ball_subset_closedBall hzB
    have hzD := hBD hzc
    have hval : (fun n => v n z) = fun n : ℕ => ∫ ω, Real.exp (-((n : ℝ) *
        (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ))) ∂euclideanWienerLaw d :=
      funext fun n => hexpr n z hzc
    rw [hval]
    have := tendsto_integral_of_dominated_convergence (μ := euclideanWienerLaw d) (f := fun _ => (0 : ℝ))
      (fun _ => (1 : ℝ)) (fun n => hIm n z hzD) (integrable_const 1)
      (fun n => Eventually.of_forall fun ω => hle1 n _) (by
        filter_upwards [hf z hzD, ae_startAt_zero z, ae_pathExitTime_ne_top hd1 (isBounded_ball (x := q) (r := R)) z]
          with ω hω h0 hfin
        obtain ⟨t, ht0, ht⟩ := exists_pos_le_pathExitTime (W := ball q R) isOpen_ball (f := startAt z ω)
          (by rw [h0]; exact hzB)
        have hpos : 0 < (pathExitTime (ball q R) (startAt z ω)).toNNReal := by
          refine ht0.trans_le ?_
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
          exact ht
        have ha := hω _ hpos
        have ha' : (0 : ℝ) < (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ) :=
          NNReal.coe_pos.mpr ha
        have htop : Tendsto (fun n : ℕ => (n : ℝ) *
            (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const ha'
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop))
    simpa using this
  have hDini := Antitone.tendstoUniformlyOn_of_forall_tendsto hK hcont hanti (f := fun _ => (0 : ℝ))
    continuousOn_const hlim
  rw [Metric.tendstoUniformlyOn_iff] at hDini
  obtain ⟨n, hn⟩ := (hDini (η / 2) (half_pos hη)).exists
  refine ⟨Real.log 2 / ((n : ℝ) + 1), by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity,
    fun z hz => ?_⟩
  set r : ℝ := Real.log 2 / ((n : ℝ) + 1) with hr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 : 0 < r := by positivity
  have hnr : (n : ℝ) * r ≤ Real.log 2 := by
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hr, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hexp2 : Real.exp ((n : ℝ) * r) ≤ 2 := by
    calc Real.exp ((n : ℝ) * r) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hnr
      _ = 2 := Real.exp_log (by norm_num)
  have hzc : z ∈ closedBall q R := ball_subset_closedBall (hKB hz)
  have hzD := hBD hzc
  have hvz := hn z hz
  rw [Real.dist_eq, zero_sub, abs_neg, hexpr n z hzc] at hvz
  have hfi := (hIi n z hzD).const_mul (Real.exp ((n : ℝ) * r))
  set F : BrownianPath d → ℝ := fun ω => Real.exp ((n : ℝ) * r) * Real.exp (-((n : ℝ) *
      (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ))) with hF
  have hFnn : ∀ ω, 0 ≤ F ω := fun ω => by positivity
  have hsub : {ω | (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ) ≤ r} ⊆
      {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hF]
    simp only
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (n : ℝ) * (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ) ≤ (n : ℝ) * r :=
      mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg n)
    linarith
  have hFm : AEMeasurable (fun ω => ENNReal.ofReal (F ω)) (euclideanWienerLaw d) :=
    hfi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc euclideanWienerLaw d _ ≤ euclideanWienerLaw d {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ω)} := measure_mono hsub
    _ = 1 * euclideanWienerLaw d {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ω)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (F ω) ∂euclideanWienerLaw d := mul_meas_ge_le_lintegral₀ hFm 1
    _ = ENNReal.ofReal (∫ ω, F ω ∂euclideanWienerLaw d) :=
        (ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hFnn)).symm
    _ ≤ ENNReal.ofReal η := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hF, integral_const_mul]
        have h1 : 0 ≤ ∫ ω, Real.exp (-((n : ℝ) *
          (A (startAt z ω) (pathExitTime (ball q R) (startAt z ω)).toNNReal : ℝ))) ∂euclideanWienerLaw d :=
          integral_nonneg fun ω => (Real.exp_pos _).le
        rw [abs_of_nonneg h1] at hvz
        nlinarith [Real.exp_pos ((n : ℝ) * r)]

omit hd hD hDb hμ h hR hBD in
/-- The exit law is a law: the map is a.e. measurable from `z ∈ D`. -/
lemma aemeasurable_exitLaw_map {W : Set (Euc d)} (hW : IsOpen W) {z : Euc d} (hz : z ∈ D) :
    AEMeasurable (fun ω => (startAt z ω (pathExitTime W (startAt z ω)).toNNReal,
      A (startAt z ω) (pathExitTime W (startAt z ω)).toNNReal)) (euclideanWienerLaw d) :=
  (measurable_exit_position hW z).aemeasurable.prodMk (aemeasurable_comp_time hA.measurable
    (by filter_upwards [hA.pathwise z hz] with ω hω using hω.2.2.1)
    (isStoppingTime_pathExitTime hW z).measurable'.ennreal_toNNReal)

/-- **(C4), Paper Corollary 9.12**: the law of `(B_T, A_T)` is weakly continuous in the start `z ∈ B̄`. -/
theorem tendsto_levyProkhorovEDist_exitLaw {zs : ℕ → Euc d} {z : Euc d} (hzs : ∀ n, zs n ∈ closedBall q R)
    (hz : z ∈ closedBall q R) (hlim : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun n => levyProkhorovEDist (pcafExitLaw A (ball q R) (zs n)) (pcafExitLaw A (ball q R) z)) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have haem : ∀ y ∈ closedBall q R, AEMeasurable (fun ω => (startAt y ω (pathExitTime (ball q R) (startAt y ω)).toNNReal,
      A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal)) (euclideanWienerLaw d) := fun y hy =>
    aemeasurable_exitLaw_map hA isOpen_ball (hBD hy)
  have hprob : ∀ y ∈ closedBall q R, IsProbabilityMeasure (pcafExitLaw A (ball q R) y) := fun y hy =>
    (Measure.isProbabilityMeasure_map_iff (haem y hy)).2 inferInstance
  have : ∀ n, IsProbabilityMeasure (pcafExitLaw A (ball q R) (zs n)) := fun n => hprob _ (hzs n)
  have := hprob z hz
  set N : ℝ := ‖q‖ + R with hN
  have hball : ∀ y ∈ closedBall q R, pcafExitLaw A (ball q R) y (ballTime d N)ᶜ = 0 := by
    intro y hy
    rw [pcafExitLaw, Measure.map_apply_of_aemeasurable (haem y hy) (isClosed_ballTime N).measurableSet.compl]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_exit_mem_closedBall hd1 hR hy] with ω hω
    simp only [mem_preimage, mem_compl_iff, ballTime, mem_ofPred_eq, not_not]
    rw [mem_closedBall, dist_eq_norm] at hω
    have := norm_add_le q (startAt y ω (pathExitTime (ball q R) (startAt y ω)).toNNReal - q)
    simp only [add_sub_cancel] at this
    linarith
  obtain ⟨K, hK, hmoment⟩ := exists_lintegral_exit_le hd hDb h hA (isOpen_ball (x := q) (ε := R))
    (ball_subset_closedBall.trans hBD)
  have htail : ∀ (ε : ℝ≥0∞), 0 < ε → ∃ T : ℝ≥0, ∀ y ∈ closedBall q R,
      pcafExitLaw A (ball q R) y {p | T < p.2} ≤ ε := by
    intro ε hε
    obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, K ≤ ε * (T : ℝ≥0∞) := by
      by_cases htop : ε = ⊤
      · refine ⟨1, ?_⟩
        rw [htop]
        simp
      · refine ⟨(K / ε).toNNReal, ?_⟩
        rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hK hε.ne'), ENNReal.mul_div_cancel hε.ne' htop]
    refine ⟨T + 1, fun y hy => ?_⟩
    have hmeas : MeasurableSet {p : Euc d × ℝ≥0 | T + 1 < p.2} := measurableSet_lt measurable_const measurable_snd
    rw [pcafExitLaw, Measure.map_apply_of_aemeasurable (haem y hy) hmeas]
    set a : BrownianPath d → ℝ≥0∞ := fun ω => (A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal : ℝ≥0∞)
      with ha
    have haa : AEMeasurable a (euclideanWienerLaw d) := by
      refine (aemeasurable_comp_time hA.measurable ?_ ?_).coe_nnreal_ennreal
      · filter_upwards [hA.pathwise y (hBD hy)] with ω hω using hω.2.2.1
      · exact (isStoppingTime_pathExitTime isOpen_ball y).measurable'.ennreal_toNNReal
    have hsub : (fun ω => (startAt y ω (pathExitTime (ball q R) (startAt y ω)).toNNReal,
        A (startAt y ω) (pathExitTime (ball q R) (startAt y ω)).toNNReal)) ⁻¹' {p | T + 1 < p.2} ⊆
        {ω | ((T + 1 : ℝ≥0) : ℝ≥0∞) ≤ a ω} := fun ω hω => by
      simp only [mem_preimage, mem_ofPred_eq] at hω
      simp only [ha, mem_ofPred_eq]
      exact ENNReal.coe_le_coe.mpr hω.le
    have hMarkov := mul_meas_ge_le_lintegral₀ haa ((T + 1 : ℝ≥0) : ℝ≥0∞)
    have hle : ((T + 1 : ℝ≥0) : ℝ≥0∞) * euclideanWienerLaw d {ω | ((T + 1 : ℝ≥0) : ℝ≥0∞) ≤ a ω} ≤
        ε * ((T + 1 : ℝ≥0) : ℝ≥0∞) := by
      refine hMarkov.trans ((hmoment y (hBD hy)).trans (hT.trans ?_))
      gcongr
      simp
    have hpos : ((T + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    have hfin : ((T + 1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    refine (measure_mono hsub).trans ?_
    rw [mul_comm ε] at hle
    exact (ENNReal.mul_le_mul_iff_right hpos hfin).1 hle
  -- the Laplace transforms
  have hkernel : ∀ (l : Euc d) (s : ℝ≥0), ∃ g : Euc d → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∀ y ∈ closedBall q R, ∫ p, laplaceKernel l s p ∂pcafExitLaw A (ball q R) y =
        feynmanKacValue A s g (ball q R) y := by
    intro l s
    have hφ : ContDiffOn ℝ 2 (fun y : Euc d => Real.exp (-⟪l, y⟫_ℝ)) univ :=
      (Real.contDiff_exp.comp (contDiff_const.inner ℝ contDiff_id).neg).contDiffOn
    obtain ⟨g, hg, hgc, hgeq⟩ := exists_compactSupport_eq_on_closure (K := closedBall q R) (W := univ)
      (isCompact_closedBall q R) isOpen_univ (subset_univ _) hφ
    refine ⟨g, hg, hgc, fun y hy => ?_⟩
    rw [pcafExitLaw, integral_map (haem y hy) (continuous_laplaceKernel l s).aestronglyMeasurable, feynmanKacValue]
    refine integral_congr_ae ?_
    filter_upwards [ae_exit_mem_closedBall hd1 hR hy] with ω hω
    rw [(hgeq _ hω).1, laplaceKernel, ← Real.exp_add]
    congr 1
    ring
  refine tendsto_levyProkhorovEDist_of_laplace (N := N) _ _ (fun n => hball _ (hzs n)) (hball _ hz) ?_ ?_
  · intro ε hε
    obtain ⟨T, hT⟩ := htail ε hε
    exact ⟨T, fun n => hT _ (hzs n), hT _ hz⟩
  · intro l s
    obtain ⟨g, hg, hgc, heq⟩ := hkernel l s
    have hcont := continuousOn_feynmanKacValue_of_isRevuzPCAF hd hD hDb hμ h hR hBD hA s.coe_nonneg hg hgc
    have htend : Tendsto (fun n => feynmanKacValue A s g (ball q R) (zs n)) atTop
        (𝓝 (feynmanKacValue A s g (ball q R) z)) :=
      (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hzs⟩)
    rw [heq z hz]
    exact htend.congr fun n => (heq _ (hzs n)).symm

/-- **(C4), uniform form**: `z ↦ μ_{B,z}` is uniformly continuous on `B̄` in the Lévy–Prokhorov distance. -/
theorem exists_levyProkhorovEDist_exitLaw_le {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ closedBall q R, ∀ z' ∈ closedBall q R, dist z z' < ρ →
      levyProkhorovEDist (pcafExitLaw A (ball q R) z) (pcafExitLaw A (ball q R) z') ≤ η := by
  by_contra hcon
  push Not at hcon
  have hn : ∀ n : ℕ, ∃ z ∈ closedBall q R, ∃ z' ∈ closedBall q R, dist z z' < 1 / ((n : ℝ) + 1) ∧
      η < levyProkhorovEDist (pcafExitLaw A (ball q R) z) (pcafExitLaw A (ball q R) z') := fun n =>
    hcon _ (by positivity)
  choose zs hzs zs' hzs' hdist hgap using hn
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (isCompact_closedBall q R).tendsto_subseq hzs
  have hzero : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlim' : Tendsto (zs' ∘ φ) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    have hsum := hlim.add hzero
    simp only [add_zero] at hsum
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hsum
    simp only [Function.comp]
    have h1 := dist_triangle (zs' (φ n)) (zs (φ n)) z
    rw [dist_comm (zs' (φ n)) (zs (φ n))] at h1
    linarith [hdist (φ n)]
  have h1 := tendsto_levyProkhorovEDist_exitLaw hd hD hDb hμ h hR hBD hA (fun n => hzs (φ n)) hz hlim
  have h2 := tendsto_levyProkhorovEDist_exitLaw hd hD hDb hμ h hR hBD hA (fun n => hzs' (φ n)) hz hlim'
  have hsum : Tendsto (fun n => levyProkhorovEDist (pcafExitLaw A (ball q R) (zs (φ n))) (pcafExitLaw A (ball q R) z) +
      levyProkhorovEDist (pcafExitLaw A (ball q R) (zs' (φ n))) (pcafExitLaw A (ball q R) z)) atTop (𝓝 0) := by
    simpa using h1.add h2
  obtain ⟨n, hn⟩ := (hsum.eventually_lt_const hη).exists
  refine absurd (hgap (φ n)) (not_lt.2 ?_)
  calc _ ≤ levyProkhorovEDist (pcafExitLaw A (ball q R) (zs (φ n))) (pcafExitLaw A (ball q R) z) +
        levyProkhorovEDist (pcafExitLaw A (ball q R) z) (pcafExitLaw A (ball q R) (zs' (φ n))) :=
        levyProkhorovEDist_triangle _ _ _
    _ = _ := by rw [levyProkhorovEDist_comm (pcafExitLaw A (ball q R) z)]
    _ ≤ η := hn.le

end Ball

end ParameterizedWalk
