import GMCTilings.Clock.Positive
import BouRabeeGwynne.BrownianScaling

/-!
# The lifetime of the clock from `0` (T4 Lemma 5.1, its last step)

`totalLocal β (g, w)` is the total clock, a measurable function of the field and the path. By the exact covariance of the mollified clock, (D1) and Brownian scaling, the law of the total clock of the
cone is invariant under multiplication by `e^{β b}` (`totalLocal_coneMove`). A finite measure on `[0, ∞]` invariant under a dilation has no mass on `(0, ∞)` (`measure_ne_zero_ne_top_eq_zero`). So the
total clock is `0` or `∞` almost surely (`ae_totalLocal_eq_zero_or_top`).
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

/-- **A dilation-invariant finite measure on `[0, ∞]` has no mass on `(0, ∞)`.** -/
theorem measure_ne_zero_ne_top_eq_zero {M : Measure ℝ≥0∞} [IsFiniteMeasure M] {c : ℝ} (hc : 1 < c)
    (hinv : M.map (fun t => ENNReal.ofReal c * t) = M) : M {t | t ≠ 0 ∧ t ≠ ⊤} = 0 := by
  have hc0 : 0 < c := by linarith
  have hcE0 : ENNReal.ofReal c ≠ 0 := by simp [hc0]
  have hcET : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : Measurable fun t : ℝ≥0∞ => ENNReal.ofReal c * t := measurable_const.mul measurable_id
  let I : ℤ → Set ℝ≥0∞ := fun n => Set.Ico (ENNReal.ofReal (c ^ n)) (ENNReal.ofReal (c ^ (n + 1)))
  have hIm : ∀ n, MeasurableSet (I n) := fun n => measurableSet_Ico
  have hstep : ∀ n, M (I (n + 1)) = M (I n) := by
    intro n
    conv_lhs => rw [← hinv]
    rw [Measure.map_apply hm (hIm _)]
    congr 1
    ext t
    simp only [I, mem_preimage, mem_Ico]
    have e1 : ENNReal.ofReal (c ^ (n + 1)) = ENNReal.ofReal c * ENNReal.ofReal (c ^ n) := by
      rw [← ENNReal.ofReal_mul hc0.le, zpow_add_one₀ hc0.ne', mul_comm]
    have e2 : ENNReal.ofReal (c ^ (n + 1 + 1)) = ENNReal.ofReal c * ENNReal.ofReal (c ^ (n + 1)) := by
      rw [← ENNReal.ofReal_mul hc0.le, zpow_add_one₀ hc0.ne' (n + 1), mul_comm]
    have h1 : ∀ a b : ℝ≥0∞, ENNReal.ofReal c * a ≤ ENNReal.ofReal c * b ↔ a ≤ b := fun a b => ENNReal.mul_le_mul_iff_right hcE0 hcET
    have h2 : ∀ a b : ℝ≥0∞, ENNReal.ofReal c * a < ENNReal.ofReal c * b ↔ a < b := fun a b => by
      rw [← not_le, ← not_le, h1]
    rw [e1, e2, h1, h2, e1]
  have hconst : ∀ (n : ℤ) (k : ℕ), M (I (n + k)) = M (I n) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have : n + ((k + 1 : ℕ) : ℤ) = (n + k) + 1 := by push_cast; ring
      rw [this, hstep, ih]
  have hmono : Monotone fun n : ℤ => ENNReal.ofReal (c ^ n) := fun a b hab =>
    ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ hc.le hab)
  have hdisj : ∀ n : ℤ, Pairwise (Function.onFun Disjoint fun k : ℕ => I (n + k)) := by
    have key : ∀ (n : ℤ) (j k : ℕ), j < k → Disjoint (I (n + j)) (I (n + k)) := by
      intro n j k hjk
      refine Set.disjoint_left.2 fun t ht ht' => ?_
      have h1 : ((n : ℤ) + j + 1) ≤ n + k := by
        have : ((j : ℤ) + 1) ≤ k := by exact_mod_cast hjk
        linarith
      exact absurd (lt_of_lt_of_le ht.2 ((hmono h1).trans ht'.1)) (lt_irrefl _)
    intro n j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key n j k h
    · exact (key n k j h).symm
  have hzero : ∀ n, M (I n) = 0 := by
    intro n
    by_contra hne
    have h1 : M (⋃ k : ℕ, I (n + k)) = ∞ := by
      rw [measure_iUnion (hdisj n) fun k => hIm _]
      simp_rw [hconst]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    exact measure_ne_top M _ h1
  refine measure_mono_null (fun t ht => ?_) (measure_iUnion_null hzero)
  have hx : 0 < t.toReal := ENNReal.toReal_pos ht.1 ht.2
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hx hc
  refine mem_iUnion.2 ⟨n, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal ht.2]
    exact ENNReal.ofReal_le_ofReal hn1
  · rw [← ENNReal.ofReal_toReal ht.2]
    exact (ENNReal.ofReal_lt_ofReal_iff (zpow_pos hc0 _)).2 hn2

/-- The total clock, a measurable function of the field and the path. -/
noncomputable def totalLocal (β : ℝ) (p : DistRd d × BrownianPath d) : ℝ≥0∞ :=
  ⨆ n : ℕ, limsup (fun k : ℕ => localClock β p.1 ((1 / 2) ^ k) p.2 (n : ℝ≥0)) atTop

theorem measurable_totalLocal (β : ℝ) : Measurable (totalLocal β : DistRd d × BrownianPath d → ℝ≥0∞) :=
  Measurable.iSup fun _ => Measurable.limsup fun k => measurable_localClock β (dyadic_pos k) _

theorem totalLocal_eq {β : ℝ} {g : DistRd d} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (hf : IsGMCLimit β g ν) {z : BrownianPath d} (hex : ClockExists ν z) :
    totalLocal β (g, z) = ⨆ n : ℕ, ENNReal.ofReal (clock ν z (n : ℝ≥0)) := by
  refine iSup_congr fun n => ?_
  have ht : Tendsto (fun k : ℕ => localClock β g ((1 / 2) ^ k) z (n : ℝ≥0)) atTop (𝓝 (ENNReal.ofReal (clock ν z (n : ℝ≥0)))) := by
    refine (ENNReal.tendsto_ofReal (hex.tendsto _)).congr fun k => ?_
    exact (localClock_of_isGMCLimit hf (dyadic_pos k) z _).symm
  exact ht.limsup_eq

theorem clockApprox_smul (c : ℝ≥0∞) (ν : Measure (Euc d)) (ε : ℝ) (ω : BrownianPath d) (t : ℝ≥0) :
    clockApprox (c • ν) ε ω t = c.toReal * clockApprox ν ε ω t := by
  simp only [clockApprox_eq_timeIntegral, mollDens_smul]
  exact timeIntegral_const_mul _ _

theorem pathFrom_zero (ω : BrownianPath d) : pathFrom 0 ω = ω := by
  refine ContinuousMap.ext fun t => ?_
  simp

theorem scalePath_zero (r : ℝ≥0) (ω : BrownianPath d) : scalePath 0 r ω = scaledBrownianPath r ω := by
  refine ContinuousMap.ext fun t => ?_
  simp

/-- **The total clock under the dilation of the field and the path** (T4 (5.k), for the clock of the measure): for each fixed field, almost surely. -/
theorem ae_totalLocal_coneMove (hd : 2 ≤ d) {β Q δ : ℝ} (hQ : β * Q - β ^ 2 / 2 = 2) (hδ0 : 0 < δ) {g : DistRd d} (hg : IsGMCLimit β g (gmc β g))
    (hν : IsLocallyDecaying δ (gmc β g)) {r : ℝ≥0} (hr : 0 < r) (b : ℝ) :
    ∀ᵐ ω ∂euclideanWienerLaw d, totalLocal β (GMCTilings.coneMove Q 0 r b g, scaledBrownianPath r ω) =
      ENNReal.ofReal (Real.exp (β * b)) * totalLocal β (g, ω) := by
  have hlf : IsLocallyFiniteMeasure (gmc β g : Measure (Euc d)) := hg.1
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hlim := ae_tendsto_clockApprox_scaled (ν := gmc β g) hd hδ0 hν (0 : Euc d) (c := r) hr'
  filter_upwards [hlim, ae_clockExists (ν := gmc β g) hd hδ0 hν (0 : Euc d)] with ω hω hex
  rw [pathFrom_zero] at hex
  simp only [pathFrom_zero] at hω
  set ν : Measure (Euc d) := gmc β g with hνdef
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (β * b)) with hc
  have hcR : c.toReal = Real.exp (β * b) := ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hg' : IsGMCLimit β (GMCTilings.coneMove Q 0 r b g) (c • scaleMeasure 0 r ν) := by
    have h1 := isGMCLimit_coneMove (β := β) (Q := Q) (0 : Rd d) hr' b g ⟨_, hg⟩
    have e : β * Q - β ^ 2 / 2 - (d : ℝ) = 2 - (d : ℝ) := by rw [hQ]
    rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le, ← smul_smul] at h1
    exact h1
  have hlim2 : ∀ n : ℕ, Tendsto (fun k : ℕ => localClock β (GMCTilings.coneMove Q 0 r b g) ((1 / 2) ^ k) (scaledBrownianPath r ω) (n : ℝ≥0)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (β * b) * clock ν ω (r ^ 2 * (n : ℝ≥0))))) := by
    intro n
    refine (ENNReal.tendsto_ofReal ((hω (r ^ 2 * (n : ℝ≥0))).const_mul (Real.exp (β * b)))).congr fun k => ?_
    rw [localClock_of_isGMCLimit hg' (dyadic_pos k), clockApprox_smul, hcR, ← scalePath_zero,
      clockApprox_scale ν hr (dyadic_pos k)]
  have hL : totalLocal β (GMCTilings.coneMove Q 0 r b g, scaledBrownianPath r ω) =
      ⨆ n : ℕ, c * ENNReal.ofReal (clock ν ω (r ^ 2 * (n : ℝ≥0))) := by
    refine iSup_congr fun n => ?_
    rw [(hlim2 n).limsup_eq, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hL, totalLocal_eq hg hex, ENNReal.mul_iSup]
  have hr2 : (0 : ℝ≥0) < r ^ 2 := by positivity
  refine le_antisymm (iSup_mono' fun n => ?_) (iSup_mono' fun n => ?_)
  · obtain ⟨m, hm⟩ := exists_nat_ge (r ^ 2 * (n : ℝ≥0))
    refine ⟨m, ?_⟩
    gcongr
    exact hex.monotone hm
  · obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ≥0) / r ^ 2)
    refine ⟨m, ?_⟩
    gcongr
    refine hex.monotone ?_
    rw [div_le_iff₀ hr2] at hm
    rwa [mul_comm]

/-- **The total clock of the cone is `0` or `∞`** (T4 Lemma 5.1, the last step). -/
theorem ae_totalLocal_eq_zero_or_top (hd : 2 ≤ d) {β Q δ : ℝ} (hβ : β ≠ 0) (hQ : β * Q - β ^ 2 / 2 = 2) (hδ0 : 0 < δ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : Measurable h) (hgmc : ∀ᵐ ω ∂P, IsGMCLimit β (h ω) (gmc β (h ω)))
    (hdec : ∀ᵐ ω ∂P, IsLocallyDecaying δ (gmc β (h ω))) {r : DistRd d → ℝ} (hr : ∀ f, 0 < r f)
    (hmove : AEMeasurable (fun ω => GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω)) P)
    (hlaw : P.map (fun ω => GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω)) = P.map h) :
    ∀ᵐ ω ∂P, ∀ᵐ w ∂euclideanWienerLaw d, totalLocal β (h ω, w) = 0 ∨ totalLocal β (h ω, w) = ⊤ := by
  set m : Measure (DistRd d) := P.map h with hm
  haveI : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).mpr inferInstance
  set W := euclideanWienerLaw d with hW
  have hT := measurable_totalLocal (d := d) β
  set M : Measure ℝ≥0∞ := (m.prod W).map (totalLocal β) with hM
  haveI : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ _
  set c : ℝ := Real.exp 1 with hc
  have hc1 : 1 < c := by
    rw [hc]
    exact Real.one_lt_exp_iff.2 one_pos
  have hexp : Real.exp (β * (1 / β)) = c := by
    rw [mul_one_div_cancel hβ]
  have hMA : ∀ A : Set ℝ≥0∞, MeasurableSet A → M A = ∫⁻ ω, W {w | totalLocal β (h ω, w) ∈ A} ∂P := by
    intro A hA
    have hpre : MeasurableSet (totalLocal β ⁻¹' A : Set (DistRd d × BrownianPath d)) := hT hA
    rw [hM, Measure.map_apply hT hA, Measure.prod_apply hpre, hm, lintegral_map (measurable_measure_prodMk_left hpre) hh]
    rfl
  have hinv : M.map (fun t => ENNReal.ofReal c * t) = M := by
    have hmul : Measurable fun t : ℝ≥0∞ => ENNReal.ofReal c * t := measurable_const.mul measurable_id
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hmul hA, hMA _ (hmul hA), hMA A hA]
    set Φ : DistRd d → ℝ≥0∞ := fun g => W {w | totalLocal β (g, w) ∈ A} with hΦ
    have hpreA : MeasurableSet (totalLocal β ⁻¹' A : Set (DistRd d × BrownianPath d)) := hT hA
    have hΦm : Measurable Φ := measurable_measure_prodMk_left hpreA
    have hRHS : ∫⁻ ω, W {w | totalLocal β (h ω, w) ∈ A} ∂P = ∫⁻ ω, Φ (GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω)) ∂P := by
      have h1 : ∫⁻ ω, Φ (h ω) ∂P = ∫⁻ g, Φ g ∂(P.map h) := (lintegral_map hΦm hh).symm
      have h2 : ∫⁻ ω, Φ (GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω)) ∂P =
          ∫⁻ g, Φ g ∂(P.map fun ω => GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω)) :=
        (lintegral_map' hΦm.aemeasurable hmove).symm
      rw [h2, hlaw, ← h1]
    rw [hRHS]
    refine lintegral_congr_ae ?_
    filter_upwards [hgmc, hdec] with ω hω1 hω2
    set R : ℝ≥0 := (r (h ω)).toNNReal with hR
    have hRpos : 0 < R := by simpa [hR] using hr (h ω)
    have hRc : (R : ℝ) = r (h ω) := Real.coe_toNNReal _ (hr (h ω)).le
    -- Brownian scaling at the fixed scale
    have hscale : W.map (scaledBrownianPath R) = W := standardBrownianLaw_map_scale isStandard hRpos
    have hae := ae_totalLocal_coneMove hd hQ hδ0 hω1 hω2 hRpos (1 / β)
    rw [hRc, hexp] at hae
    have hpremeas : MeasurableSet {w : BrownianPath d | totalLocal β (GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω), w) ∈ A} :=
      (measurable_const.prodMk measurable_id) hpreA
    have e1 : Φ (GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω)) =
        W {w | totalLocal β (GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω), scaledBrownianPath R w) ∈ A} := by
      show W {w | totalLocal β (GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω), w) ∈ A} = _
      conv_lhs => rw [← hscale]
      rw [Measure.map_apply (measurable_scaledBrownianPath R) hpremeas]
      rfl
    rw [e1]
    refine measure_congr ?_
    filter_upwards [hae] with w hw
    refine propext ?_
    change ENNReal.ofReal c * totalLocal β (h ω, w) ∈ A ↔ totalLocal β (GMCTilings.coneMove Q 0 (r (h ω)) (1 / β) (h ω), scaledBrownianPath R w) ∈ A
    rw [hw]
  have hnull := measure_ne_zero_ne_top_eq_zero hc1 hinv
  have hmeasSet : MeasurableSet {t : ℝ≥0∞ | t ≠ 0 ∧ t ≠ ⊤} :=
    (measurableSet_singleton 0).compl.inter (measurableSet_singleton ⊤).compl
  rw [hMA _ hmeasSet, lintegral_eq_zero_iff'] at hnull
  · filter_upwards [hnull] with ω hω
    have hω' : W {w | totalLocal β (h ω, w) ≠ 0 ∧ totalLocal β (h ω, w) ≠ ⊤} = 0 := hω
    rw [measure_eq_zero_iff_ae_notMem] at hω'
    filter_upwards [hω'] with w hw
    by_contra hcon
    push_neg at hcon
    exact hw ⟨hcon.1, hcon.2⟩
  · have hpre : MeasurableSet (totalLocal β ⁻¹' {t : ℝ≥0∞ | t ≠ 0 ∧ t ≠ ⊤} : Set (DistRd d × BrownianPath d)) := hT hmeasSet
    exact ((measurable_measure_prodMk_left hpre).comp hh).aemeasurable

end GMCTilings
