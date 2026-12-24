import ChargeContinuity.B3Model

/-!
# `StB3`, part 4: open sites and the model; the bound (b) at the site `(0,0)`

* `ae_prob`: almost surely all normalized measures are probability measures.
* `ae_reg_Xk`: almost surely the metrics `D_t(X_k)`, `t ∈ T`, are locally regular; then the codes have the values of the internal distances (`dear_eq`).
* `openSite_iff`: then "open" is `Opn` for the normalized measures and the dear pairs of the codes.
* `not_open_zero`: `P((0,0) is not open) ≤ 100 Σ_e p₁`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist LSCOn)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B3
open Skel

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the compact ball of the costs of the site `(k,i)` -/
def cF (k : ℕ) (i : Zd d) : Closeds (Space d) := ⟨Metric.closedBall (sctr k i) (L0 d * msh k), Metric.isClosed_closedBall⟩

omit [NeZero d] in
theorem isCompact_cF (k : ℕ) (i : Zd d) : IsCompact (cF k i : Set (Space d)) := isCompact_closedBall _ _

omit [NeZero d] in
theorem measurableSet_sball (k : ℕ) (i : Zd d) : MeasurableSet (sball k i) := Metric.isClosed_closedBall.measurableSet

/-- the units of the level `k` -/
def cst (χ : ℝ → ℝ) (T : Set ℝ) (k : ℕ) (t : T) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (k * χ t))

section Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_prob (S : Setup K P) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < √(2 * d)) : ∀ᵐ ω ∂P, ∀ (k : ℕ) (i : Zd d), IsProbabilityMeasure (smeas S β k i ω) := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [CanHi.ae_isVagueLimitSeq_apxK S β k, CanHi.ae_chaosK_pos S k.cast_nonneg (CanHi.sq_lt_of_lt_sqrt h0 h1)] with ω h2 h3 i
  have : IsLocallyFiniteMeasure (chaosK S β k ω) := h2.1
  have hpos : chaosK S β k ω (sball k i) ≠ 0 := ((h3 _ Metric.isOpen_ball (Metric.nonempty_ball.2 (div_pos (msh_pos k) (by norm_num : (0 : ℝ) < 32)))).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
  exact cond_isProbabilityMeasure_of_finite hpos (isCompact_closedBall _ _).measure_lt_top.ne

variable {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β R : ℝ} {T : Set ℝ} {S : Setup K P} {k : ℕ} {i : Zd d} {ω : Ω}

/-- the dear pairs from codes with the right values -/
theorem dear_eq {φ : T → LSCOn (cF k i)} (h : ∀ (t : T) (x y : cF k i), φ t (x, y) = intDist (D t (Xk S k ω)).toExtMetric (cF k i) x y) :
    dear S χ D T R k i ω = dearC (cF k i) (cst χ T k) (ENNReal.ofReal R) φ := by
  ext p
  simp only [dear, dearC, mem_ofPred_eq, Subtype.exists]
  refine exists_congr fun t => ⟨fun ⟨ht, h1⟩ => ⟨ht, ?_⟩, fun ⟨ht, h1⟩ => ⟨ht, ?_⟩⟩
  · rw [evc_code (h ⟨t, ht⟩)]; exact h1
  · rw [evc_code (h ⟨t, ht⟩)] at h1; exact h1

theorem openSite_iff (h : ∀ (k : ℕ) (i : Zd d), IsProbabilityMeasure (smeas S β k i ω)) :
    OpenSite S χ D β T R k i ω ↔ Opn (sball k i) (smeas S β k i ω) (fun e : Dir d => smeas S β (nb k i e).1 (nb k i e).2 ω) (dear S χ D T R k i ω) := by
  have hg : {z | ¬ GoodPt S χ D β T R k i ω z} = (gd (sball k i) (fun e : Dir d => smeas S β (nb k i e).1 (nb k i e).2 ω) (dear S χ D T R k i ω))ᶜ := by
    ext z
    refine not_congr (and_congr_right fun _ => ?_)
    exact forall_edge_iff (p := fun k' i' => smeas S β k' i' ω {z' | (z, z') ∈ dear S χ D T R k i ω} ≤ 1 / 10)
  rw [OpenSite, hg]
  exact ⟨fun h1 => h1.2.2, fun h1 => ⟨h _ _, fun _ _ _ => h _ _, h1⟩⟩

theorem measurable_smeas (S : Setup K P) (β : ℝ) (k : ℕ) (i : Zd d) : Measurable (smeas S β k i) := measurable_cond (measurableSet_sball k i) (CanHi.measurable_chaosK S β k)

theorem smeas_le (S : Setup K P) (β : ℝ) (k : ℕ) (i : Zd d) (ω : Ω) : smeas S β k i ω univ ≤ 1 := cond_univ_le _ _

end Point

omit [NeZero d] in
/-- the code of a regular metric is a Borel function of the metric -/
theorem code_eq {F : Closeds (Space d)} {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) : Lem.code F M.toExtMetric = Lem.wcode F (M, 0) := by
  rw [← Lem.code_exp hM]
  congr 1
  have e : (fun x => Real.exp ((0 : C(Space d, ℝ)) x)) = fun _ : Space d => (1 : ℝ) := funext fun _ => Real.exp_zero
  rw [e, NonposCharge.Proofs.weylMet_one hM]

omit [NeZero d] in
theorem wcode_values {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) (x y : F) : Lem.wcode F (M, 0) (x, y) = intDist M.toExtMetric F x y := by
  have h := Lem.code_apply_exp hF hM 0 (x, y)
  have e : (fun x => Real.exp ((0 : C(Space d, ℝ)) x)) = fun _ : Space d => (1 : ℝ) := funext fun _ => Real.exp_zero
  rw [e, NonposCharge.Proofs.weylMet_one hM, code_eq hM] at h
  exact h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β R : ℝ} {T : Set ℝ}

theorem ae_reg_Xk (hD : IsFam K χ D) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (S : Setup K P) (k : ℕ) : ∀ᵐ ω ∂P, ∀ t : T, Tkt.Reg (D t (Xk S k ω)).toExtMetric := by
  have := S.isProbabilityMeasure
  have := hT.to_subtype
  exact ae_all_iff.2 fun t => A7.ae_reg (hD t (hT0 t t.2)) P (Xk S k) (A2.isAdmissible_Xk S k)

/-- **(b) at the site `(0,0)`** -/
theorem not_open_zero (hD : IsFam K χ D) (h0 : 0 ≤ β) (h1 : β < √(2 * d)) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) {p₁ : ℝ} (hU : Up K χ D β T R p₁) (S : Setup K P) :
    P {ω | ¬ OpenSite S χ D β T R 0 0 ω} ≤ 100 * (Fintype.card (Dir d) * ENNReal.ofReal p₁) := by
  have := hT.to_subtype
  let φ : Ω → (t : T) → LSCOn (cF 0 (0 : Zd d)) := fun ω t => Lem.wcode (cF 0 0) (D t (Xk S 0 ω), 0)
  have hφ : Measurable φ := measurable_pi_iff.2 fun t => (Lem.measurable_wcode (isCompact_cF _ _)).comp (((hD t (hT0 t t.2)).measurable.comp (A2.measurable_Xk S 0)).prodMk measurable_const)
  let G : Set (Ω × Space d × Space d) := {q | q.2 ∈ dearC (cF 0 0) (cst χ T 0) (ENNReal.ofReal R) (φ q.1)}
  have hG : MeasurableSet G := measurableSet_dearC _ _ _ hφ
  have hGω : ∀ᵐ ω ∂P, {p | (ω, p) ∈ G} = dear S χ D T R 0 0 ω := by
    filter_upwards [ae_reg_Xk hD hT hT0 S 0] with ω h
    exact (dear_eq fun t x y => wcode_values (isCompact_cF _ _) (h t) x y).symm
  have e1 : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ OpenSite S χ D β T R 0 0 ω} → ω ∈ {ω | ¬ Opn (sball 0 0) (smeas S β 0 0 ω) (fun e : Dir d => smeas S β (nb 0 0 e).1 (nb 0 0 e).2 ω) {p | (ω, p) ∈ G}} := by
    filter_upwards [hGω, ae_prob S h0 h1] with ω h2 h3 h4
    have h5 : ¬ _ := h4
    rw [openSite_iff h3, ← h2] at h5; exact h5
  refine (measure_mono_ae e1).trans ((measure_not_opn_le P (measurable_smeas S β 0 0) (smeas_le S β 0 0) (fun e => measurable_smeas S β _ _) (fun e ω => smeas_le S β _ _ ω) hG fun ω => cond_compl _ (measurableSet_sball 0 0)).trans ?_)
  refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal p₁) fun e _ => ?_).trans (by rw [nsmul_eq_mul]; rfl)) _
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hU S _ _ (isEdge_nb 0 0 e))
  filter_upwards [hGω] with ω h2
  rw [h2]

end ChargeContinuity.B3
