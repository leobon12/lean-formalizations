import ChargeContinuity.S6aDet
import ChargeContinuity.SkelSJoin1
import ChargeContinuity.C11

/-!
# `StS6a`: the simultaneous data (low), (up) for a countable set of parameters

`main : StS5 d → StS6a d`, `main' : StS4a d → StS6a d`, the exact statement `Skel.StS6a`.

Proof. One noise is enough: the two failure probabilities are values of measures which are the same for every noise (`low_transfer`, `lint_eq`), and they decrease to `0` as `θ = 1/(n+1)`, `R = n+1`, `n → ∞`, if almost surely
* `inf_{s ∈ S} T_X(D_s^X) > 0` (`ae_low`: `StS5` for `h`, then remove `G`), and
* `sup_{s ∈ S} cost_s(z,z') < ∞` for almost all sample points `z, z'` (`ae_up`: `StCH`, the points are regular for `h` with `q = c - β ≤ q(s)`; `StS4b`; then remove `G`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible)
open NonposCharge (Setup weylMet intDist)
open HigherDimLFPP.Perc (Zd LAdj)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S6a

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β : ℝ} {T : Set ℝ}

/-- a decreasing sequence of events, almost surely not all of them -/
theorem tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n)) (ha : Antitone A) (h : ∀ᵐ ω ∂P, ∃ n, ω ∉ A n) :
    Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ n, A n) = 0 := measure_mono_null (fun ω hω => by
    change ¬ _
    push Not
    exact mem_iInter.1 hω) (ae_iff.1 h)
  rwa [h2] at h1

/-! ### (low) -/

/-- the fields for which (low) fails -/
def lowBad (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ) : Set (Distr d) := {g | ∃ t ∈ T, TX (D t g).toExtMetric < ENNReal.ofReal θ}

theorem measurableSet_lowBad (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (θ : ℝ) : MeasurableSet (lowBad D T θ) := by
  have e : lowBad D T θ = ⋃ t ∈ T, {g | TX (D t g).toExtMetric < ENNReal.ofReal θ} := by ext g; simp [lowBad]
  rw [e]
  exact MeasurableSet.biUnion hT fun t ht => measurableSet_lt (A4u.measurable_TX.comp (hD t (h0 t ht)).measurable) measurable_const

theorem low_transfer (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀) {θ p₀ : ℝ}
    (h : P₀ (S₀.Hfine ⁻¹' lowBad D T θ) ≤ ENNReal.ofReal p₀) : Low K D T θ p₀ := fun {Ω _ P} S => by
  have e : {ω | ¬ ∀ t ∈ T, ENNReal.ofReal θ ≤ TX (D t (S.Hfine ω)).toExtMetric} = S.Hfine ⁻¹' lowBad D T θ := by ext ω; simp [lowBad]
  have hm := measurableSet_lowBad (K := K) (χ := χ) hD hT h0 θ
  rw [Off, e, ← Measure.map_apply S.fine.measurable hm, A2.map_Hfine_eq S S₀, Measure.map_apply S₀.fine.measurable hm]
  exact h

/-! ### (up) -/

/-- the dear pairs as a set of pairs (field, two points) -/
def dr (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (R : ℝ) : Set (Distr d × (Space d × Space d)) :=
  {x | ∃ t ∈ T, ENNReal.ofReal R < ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) * χ t)) * intDist (D t x.1).toExtMetric (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d * msh 0)) x.2.1 x.2.2}

theorem measurableSet_dr (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (R : ℝ) : MeasurableSet (dr χ D T R) := by
  have e : dr χ D T R = ⋃ t ∈ T, {x | ENNReal.ofReal R < ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) * χ t)) * intDist (D t x.1).toExtMetric (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d * msh 0)) x.2.1 x.2.2} := by
    ext x; simp [dr]
  rw [e]
  exact MeasurableSet.biUnion hT fun t ht => measurableSet_lt measurable_const
    (((C10.measurable_intDist (isCompact_closedBall _ _)).comp (((hD t (h0 t ht)).measurable.comp measurable_fst).prodMk measurable_snd)).const_mul _)

omit [NeZero d] in
theorem dr_anti (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) {R R' : ℝ} (h : R ≤ R') : dr χ D T R' ⊆ dr χ D T R :=
  fun _ ⟨t, ht, h1⟩ => ⟨t, ht, (ENNReal.ofReal_le_ofReal h).trans_lt h1⟩

/-- the mass of the dear pairs, as a function of all fields of the noise -/
def Ms (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ) (k' : ℕ) (i' : Zd d) (p : Noi.All d) : ℝ≥0∞ :=
  (((B3.cA β 0 p)[|sball 0 (0 : Zd d)]).prod ((B3.cA β k' p)[|sball k' i'])) (Prod.mk (p.2.2.2 (B3.scl 0)) ⁻¹' dr χ D T R)

omit [NeZero d] in
theorem Ms_le_one (R : ℝ) (k' : ℕ) (i' : Zd d) (p : Noi.All d) : Ms χ D β T R k' i' p ≤ 1 := by
  refine (measure_mono (subset_univ _)).trans ?_
  rw [Measure.prod_apply MeasurableSet.univ]
  simp only [preimage_univ, lintegral_const]
  exact mul_le_one' (B3.cond_univ_le _ _) (B3.cond_univ_le _ _)

theorem measurable_Ms (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (R : ℝ) (k' : ℕ) (i' : Zd d) : Measurable (Ms χ D β T R k' i') := by
  let κ : ∀ (k : ℕ) (i : Zd d), Kernel (Noi.All d) (Space d) := fun k i => ⟨fun p => (B3.cA β k p)[|sball k i], B3.measurable_cond Metric.isClosed_closedBall.measurableSet (B3.measurable_cA β k)⟩
  have hκ : ∀ k i, IsFiniteKernel (κ k i) := fun k i => ⟨1, ENNReal.one_lt_top, fun p => B3.cond_univ_le _ _⟩
  have hs : MeasurableSet {x : Noi.All d × (Space d × Space d) | (x.1.2.2.2 (B3.scl 0), x.2) ∈ dr χ D T R} :=
    (((measurable_pi_apply (B3.scl 0)).comp (measurable_snd.snd.snd.comp measurable_fst)).prodMk measurable_snd) (measurableSet_dr hD hT h0 R)
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ 0 0 ×ₖ κ k' i') hs
  have e : Ms χ D β T R k' i' = fun p => (κ 0 0 ×ₖ κ k' i') p (Prod.mk p ⁻¹' {x : Noi.All d × (Space d × Space d) | (x.1.2.2.2 (B3.scl 0), x.2) ∈ dr χ D T R}) := by
    funext p
    rw [Kernel.prod_apply]; rfl
  rw [e]; exact h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem dear_iff (S : Setup K P) (R : ℝ) (ω : Ω) : dear S χ D T R 0 0 ω = Prod.mk ((Noi.all S ω).2.2.2 (B3.scl 0)) ⁻¹' dr χ D T R := by
  have e : (Noi.all S ω).2.2.2 (B3.scl 0) = Xk S 0 ω := by rw [Skel.Xk_eq]; rfl
  rw [e]; rfl

theorem ae_Ms (S : Setup K P) (β R : ℝ) (k' : ℕ) (i' : Zd d) : ∀ᵐ ω ∂P, ((smeas S β 0 0 ω).prod (smeas S β k' i' ω)) (dear S χ D T R 0 0 ω) = Ms χ D β T R k' i' (Noi.all S ω) := by
  filter_upwards [B3.ae_cA S β 0, B3.ae_cA S β k'] with ω h1 h2
  rw [dear_iff, smeas, smeas, h1, h2]; rfl

/-- the integral in (up) is the same for every noise -/
theorem lint_eq (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (S : Setup K P) (R : ℝ) (k' : ℕ) (i' : Zd d) :
    ∫⁻ ω, ((smeas S β 0 0 ω).prod (smeas S β k' i' ω)) (dear S χ D T R 0 0 ω) ∂P = ∫⁻ p, Ms χ D β T R k' i' p ∂(P.map (Noi.all S)) := by
  rw [lintegral_map (measurable_Ms hD hT h0 R k' i') (Noi.measurable_all S)]
  exact lintegral_congr_ae (ae_Ms S β R k' i')

theorem up_transfer (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀) {R p₁ : ℝ}
    (h : ∀ (k' : ℕ) (i' : Zd d), IsEdge 0 0 k' i' → ∫⁻ ω, ((smeas S₀ β 0 0 ω).prod (smeas S₀ β k' i' ω)) (dear S₀ χ D T R 0 0 ω) ∂P₀ ≤ ENNReal.ofReal p₁) : Up K χ D β T R p₁ := fun {Ω _ P} S k' i' he => by
  rw [lint_eq hD hT h0, Noi.map_all_eq S S₀, ← lint_eq hD hT h0 S₀]
  exact h k' i' he

/-- if almost all pairs have a finite supremum of the costs, the integral in (up) tends to `0` -/
theorem tendsto_up (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (S : Setup K P) (k' : ℕ) (i' : Zd d)
    (h : ∀ᵐ ω ∂P, ∀ᵐ q ∂((smeas S β 0 0 ω).prod (smeas S β k' i' ω)), ∃ C : ℝ, q ∉ dear S χ D T C 0 0 ω) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ((smeas S β 0 0 ω).prod (smeas S β k' i' ω)) (dear S χ D T (n + 1) 0 0 ω) ∂P) atTop (𝓝 0) := by
  have := S.isProbabilityMeasure
  have hle : ∀ (R : ℝ), ∀ᵐ ω ∂P, ((smeas S β 0 0 ω).prod (smeas S β k' i' ω)) (dear S χ D T R 0 0 ω) ≤ 1 := fun R => (ae_Ms S β R k' i').mono fun ω h1 => h1.trans_le (Ms_le_one _ _ _ _)
  have key := tendsto_lintegral_of_dominated_convergence' (μ := P) (F := fun (n : ℕ) ω => ((smeas S β 0 0 ω).prod (smeas S β k' i' ω)) (dear S χ D T (n + 1) 0 0 ω)) (f := fun _ => 0) (fun _ => 1)
    (fun n => (((measurable_Ms hD hT h0 (n + 1) k' i').comp (Noi.measurable_all S)).aemeasurable).congr ((ae_Ms S β (n + 1) k' i').mono fun ω h1 => h1.symm)) (fun n => hle (n + 1)) (by simp) ?_
  · simpa using key
  filter_upwards [h] with ω h1
  have hf : ∀ (k : ℕ) (i : Zd d), IsFiniteMeasure (smeas S β k i ω) := fun k i => ⟨(B3.smeas_le S β k i ω).trans_lt ENNReal.one_lt_top⟩
  refine tendsto_zero (fun n => ?_) (fun m n hmn => dear_anti S Subset.rfl (by gcongr) 0 0 ω) (h1.mono fun q ⟨C, hC⟩ => ?_)
  · rw [dear_iff]; exact measurable_prodMk_left (measurableSet_dr hD hT h0 _)
  · obtain ⟨n, hn⟩ := exists_nat_ge C
    exact ⟨n, fun h2 => hC (dear_anti S Subset.rfl (by linarith) 0 0 ω h2)⟩

/-! ### The two almost sure facts -/

variable {a b : ℝ}

omit [NeZero d] in
/-- a compact set carries a bound of `|G|` -/
theorem exists_bound (G : C(Space d, ℝ)) (r : ℝ) : ∃ M : ℝ, ∀ x ∈ Metric.closedBall (0 : Space d) r, |G x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space d) r).exists_bound_of_continuousOn G.continuous.continuousOn
  exact ⟨M, hM⟩

/-- `inf_{s ∈ T} T_X(D_s^X) > 0` -/
theorem ae_low (hd : 2 ≤ d) (hS5 : StS5 d) (hD : IsFam K χ D) (ha : 0 < a) (hab : a < b) (hI : Incr K χ D (Icc a b)) (hT : T.Countable) (hTI : T ⊆ Icc a b) (S : Setup K P) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, S.Hfine ω ∉ lowBad D T (1 / (n + 1)) := by
  obtain ⟨p₀, hp₀⟩ := hS5 K χ D hD a b ha hab hI
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ : 2 * √(d : ℝ) ≤ 2 * d := by
    have : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  obtain ⟨w, hw⟩ := SkelS.exists_tpl (d := d) (p := max p₀ 0) (ρ := 2 * d) (R := 2 * d + 1) (le_max_right _ _) (by linarith) (by linarith)
  filter_upwards [hp₀ _ (le_max_left _ _) 0 _ w _ hw T hT hTI (Metric.closedBall 0 (2 * d)) hw.compact hw.subset 1 one_pos S, ae_X hd hD hT (fun t ht => ha.trans_le (hTI ht).1) S] with ω ⟨m, hm, h1⟩ h2
  obtain ⟨M, hM⟩ := exists_bound (S.G ω) (2 * d)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos (Real.exp_pos (-(b * M))) hm)
  refine ⟨n, fun ⟨s, hs, h3⟩ => h3.not_ge ?_⟩
  have h4 := le_TX (h2 s hs).1 (ha.le.trans (hTI hs).1) (hTI hs).2 hρ hM hw.subset hw.weight.plateau (h1 s hs)
  rw [← (h2 s hs).2, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h4
  exact (ENNReal.ofReal_le_ofReal hn.le).trans h4

/-- `sup_{s ∈ T} cost_s < ∞` at almost all sample points -/
theorem ae_up (hd : 2 ≤ d) (hD : IsFam K χ D) (ha : 0 < a) (hI : Incr K χ D (Icc a b)) (hT : T.Countable) (hTI : T ⊆ Icc a b) {c : ℝ} (hc : 0 < c)
    (hq : ∀ t ∈ Icc a b, c ≤ chg χ t + β) (S : Setup K P) {k' : ℕ} {i' : Zd d} (he : IsEdge 0 0 k' i') :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂((smeas S β 0 0 ω).prod (smeas S β k' i' ω)), ∃ C : ℝ, q ∉ dear S χ D T C 0 0 ω := by
  have := S.isProbabilityMeasure
  obtain ⟨φ, hφ⟩ := D7.exists_pin_ball (d := d)
  obtain ⟨p₀, hp₀⟩ := SkelS.stS4b K χ D a b hI φ (hφ.trans Metric.ball_subset_closedBall)
  have hL : 1000 ≤ L0 d := by rw [L0]; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨w, hw⟩ := SkelS.exists_tpl (d := d) (p := max p₀ 0) (ρ := 9) (R := L0 d) (le_max_right _ _) (by norm_num) (by linarith)
  have h4b : ∀ᵐ ω ∂P, ∀ N : ℕ, _ := ae_all_iff.2 fun N : ℕ => hp₀ _ (le_max_left _ _) 0 _ w _ hw 0 9 Subset.rfl (c - β) (c / 2) 0 N (half_pos hc) T hT hTI S
  have hCH := fun k => (CanHi.ae_ae_thick_chaosK S β k)
  filter_upwards [h4b, ae_X hd hD hT (fun t ht => ha.trans_le (hTI ht).1) S, ae_avg hd S φ (Metric.isBounded_closedBall (x := (0 : Space d)) (r := 9)) (show 0 < c / 4 by positivity), hCH 0, hCH k'] with ω h1 h2 h3 h4 h5
  have hf : ∀ (k : ℕ) (i : Zd d), IsFiniteMeasure (smeas S β k i ω) := fun k i => ⟨(B3.smeas_le S β k i ω).trans_lt ENNReal.one_lt_top⟩
  have hmem : ∀ (k : ℕ) (i : Zd d), (∀ᵐ x ∂chaosK S β k ω, Tendsto (fun i : ℕ => S.H 0 i x ω / (i * Real.log 2)) atTop (𝓝 (-β))) →
      ∀ᵐ x ∂smeas S β k i ω, x ∈ sball k i ∧ Tendsto (fun i : ℕ => S.H 0 i x ω / (i * Real.log 2)) atTop (𝓝 (-β)) := fun k i h =>
    (ae_cond_mem Metric.isClosed_closedBall.measurableSet).and (cond_absolutelyContinuous.ae_le h)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hmem 0 0 h4), Measure.quasiMeasurePreserving_snd.ae (hmem k' i' h5)] with q hq1 hq2
  obtain ⟨-, e1, -, e2⟩ := C11.edge_pts he hq1.1 hq2.1
  have m1 : q.1 ∈ Metric.closedBall (0 : Space d) 9 := by rw [mem_closedBall_zero_iff]; linarith
  have m2 : q.2 ∈ Metric.closedBall (0 : Space d) 9 := by
    rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le q.2 q.1
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨N₁, r1⟩ := exists_reg hc h3 m1 hq1.2
  obtain ⟨N₂, r2⟩ := exists_reg hc h3 m2 hq2.2
  obtain ⟨⟨C, hC⟩, -⟩ := h1 (max N₁ N₂)
  obtain ⟨M, hM⟩ := exists_bound (S.G ω) (L0 d)
  refine ⟨Real.exp (b * M) * C, ?_⟩
  rintro ⟨s, hs, h6⟩
  refine h6.not_ge ?_
  have h7 : c - β ≤ chg χ s := by linarith [hq s (hTI hs)]
  have h8 := hC s ⟨hs, h7⟩ q.1 ⟨m1, r1.mono le_rfl le_rfl (by push_cast; exact le_max_left _ _)⟩ q.2 ⟨m2, r2.mono le_rfl le_rfl (by push_cast; exact le_max_right _ _)⟩
  have h9 := intDist_le (h2 s hs).1 (ha.le.trans (hTI hs).1) (hTI hs).2 hM hw.weight.one_le q.1 q.2
  rw [← (h2 s hs).2] at h9
  rw [ecost_zero, show sctr 0 (0 : Zd d) = 0 from HigherDimLFPP.DGZ.latPt_zero _, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact h9.trans (mul_le_mul_right h8 _)

/-- (low) for some `θ` -/
theorem exists_low (hd : 2 ≤ d) (hS5 : StS5 d) (hD : IsFam K χ D) (ha : 0 < a) (hab : a < b) (hI : Incr K χ D (Icc a b)) (hT : T.Countable) (hTI : T ⊆ Icc a b) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ Low K D T θ p₀ := by
  have h0 : ∀ t ∈ T, 0 < t := fun t ht => ha.trans_le (hTI ht).1
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  have hl : Tendsto (fun n : ℕ => P₀ (S₀.Hfine ⁻¹' lowBad D T (1 / (n + 1)))) atTop (𝓝 0) := by
    refine tendsto_zero (fun n => S₀.fine.measurable (measurableSet_lowBad hD hT h0 _)) (fun m n hmn ω => ?_) (ae_low hd hS5 hD ha hab hI hT hTI S₀)
    rintro ⟨t, ht, h⟩
    exact ⟨t, ht, h.trans_le (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by gcongr)))⟩
  obtain ⟨n, hn⟩ := (hl.eventually_le_const (ENNReal.ofReal_pos.2 hp₀)).exists
  refine ⟨1 / (n + 1), by positivity, ?_, low_transfer hD hT h0 S₀ hn⟩
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- (up) for some `R` -/
theorem exists_up (hd : 2 ≤ d) (hD : IsFam K χ D) (ha : 0 < a) (hI : Incr K χ D (Icc a b)) (hT : T.Countable) (hTI : T ⊆ Icc a b) {c : ℝ} (hc : 0 < c)
    (hq : ∀ t ∈ Icc a b, c ≤ chg χ t + β) {p₁ : ℝ} (hp₁ : 0 < p₁) : ∃ R : ℝ, 1 ≤ R ∧ Up K χ D β T R p₁ := by
  have h0 : ∀ t ∈ T, 0 < t := fun t ht => ha.trans_le (hTI ht).1
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  let I : ℕ → ℕ × Zd d → ℝ≥0∞ := fun n e => ∫⁻ ω, ((smeas S₀ β 0 0 ω).prod (smeas S₀ β e.1 e.2 ω)) (dear S₀ χ D T (n + 1) 0 0 ω) ∂P₀
  have hu : ∀ᶠ n : ℕ in atTop, ∀ e ∈ Finset.range 2 ×ˢ Finset.Icc (-1 : Zd d) 1, IsEdge 0 0 e.1 e.2 → I n e ≤ ENNReal.ofReal p₁ := by
    refine (Finset.eventually_all _).2 fun e _ => ?_
    by_cases he : IsEdge 0 0 e.1 e.2
    · have h1 : Tendsto (fun n => I n e) atTop (𝓝 0) := tendsto_up hD hT h0 S₀ e.1 e.2 (ae_up hd hD ha hI hT hTI hc hq S₀ he)
      exact (h1.eventually_le_const (ENNReal.ofReal_pos.2 hp₁)).mono fun n hn _ => hn
    · exact .of_forall fun n h => (he h).elim
  obtain ⟨m, hm⟩ := hu.exists
  exact ⟨m + 1, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], up_transfer hD hT h0 S₀ fun k' i' he => hm (k', i') (C11.edge_mem he) he⟩

/-- **`StS6a`**, the exact statement, from `StS5` -/
theorem main (hd : 2 ≤ d) (hS5 : StS5 d) : StS6a d := by
  intro K χ D hD a b ha hab hI β c _ _ hc hq T hT hTI p₀ p₁ hp₀ hp₁
  obtain ⟨θ, h1, h2, h3⟩ := exists_low hd hS5 hD ha hab hI hT hTI hp₀
  obtain ⟨R, h4, h5⟩ := exists_up hd hD ha hI hT hTI hc hq hp₁
  exact ⟨θ, R, hT, hTI, h1, h2, h4, h3, h5⟩

/-- **`StS6a`** from `StS4a` -/
theorem main' (hd : 2 ≤ d) (hS4a : StS4a d) : StS6a d := main hd (S5.main hd hS4a)

end ChargeContinuity.S6a
