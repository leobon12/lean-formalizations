import ChargeContinuity.SkelDSeam4
import ChargeContinuity.A5Skel
import ChargeContinuity.A4u
import ChargeContinuity.P4
import ChargeContinuity.B9Field
import ChargeContinuity.A6Ex

/-!
# `StD7`, part 2: measurability of `Z`, uniqueness of its law, the second moment, the data of (4.8)

* `Zt_eq_iInf`, `aemeasurable_Zt`: `Z(M)` is an infimum over codes of paths, so it is a.e. measurable for every random locally regular metric.
* `integral_log_eq`: `E log Z_t` is the same for every noise: the field pinned by `η` has the law `Nrm.law η`, and `g ↦ Z(D(g))` is a.e. measurable for this law. This is the hypothesis `hL` of `DSeam.stD7c_of`.
* `lintegral_sq_le`: a square integral from exponential tails, without measurability.
* `exists_pin_ball`, `main_w`: a pin in the unit ball and the weight of (4.8).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence StrongConfluence.Tkt
open NonposCharge (Setup)
open ChargeContinuity.Skel ChargeContinuity.A5
open scoped Distributions ENNReal NNReal unitInterval

namespace ChargeContinuity.D7
variable {d : ℕ} [NeZero d]

/-! ### `Z` is an infimum over codes -/

/-- a metric, with the ends of a code, and the code -/
def rec' (q : LSCMetric (Space d) × (C(I, Space d) × ℝ)) : (LSCMetric (Space d) × (Space d × Space d)) × (C(I, Space d) × ℝ) := ((q.1, (q.2.1 0, q.2.1 1)), q.2)

omit [NeZero d] in
theorem measurable_rec' : Measurable (rec' (d := d)) := by
  have hf : Measurable fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => q.2.1 := by fun_prop
  exact (measurable_fst.prodMk (((continuous_eval_const (0 : I)).measurable.comp hf).prodMk ((continuous_eval_const (1 : I)).measurable.comp hf))).prodMk measurable_snd

/-- the codes of the paths in the unit ball with increasing first coordinate of the ends -/
def Bz (d : ℕ) [NeZero d] : Set (LSCMetric (Space d) × (C(I, Space d) × ℝ)) := rec' ⁻¹' (codesIn (Metric.ball 0 1) ∩ {q | q.1.2.1 0 < q.1.2.2 0})

theorem measurable_coord : Measurable fun x : Space d => (x 0 : ℝ) := (by fun_prop : Continuous fun x : Space d => (x 0 : ℝ)).measurable

theorem measurableSet_Bz : MeasurableSet (Bz d) :=
  measurable_rec' ((measurableSet_codesIn Metric.isOpen_ball).inter (measurableSet_lt (measurable_coord.comp measurable_fst.snd.fst) (measurable_coord.comp measurable_fst.snd.snd)))

/-- the cost of a code -/
def Fz (w : Space d → ℝ) (Pw : ℝ) (q : LSCMetric (Space d) × (C(I, Space d) × ℝ)) : ℝ≥0∞ := codeCost w (Metric.ball 0 1) (rec' q) / ENNReal.ofReal ((q.2.1 1 0 - q.2.1 0 0) ^ Pw)

theorem measurable_Fz {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) : Measurable (Fz w Pw) := by
  have hr := measurable_rec' (d := d)
  have h0 : Measurable fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => (q.2.1 0 0 : ℝ) := measurable_coord.comp hr.fst.snd.fst
  have h1 : Measurable fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => (q.2.1 1 0 : ℝ) := measurable_coord.comp hr.fst.snd.snd
  exact ((measurable_codeCost Metric.isOpen_ball hw).comp hr).div ((h1.sub h0).pow_const Pw).ennreal_ofReal

theorem Zt_eq_iInf {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) (M : LSCMetric (Space d)) (hM : Reg M.toExtMetric) : ⨅ t, ⨅ _ : (M, t) ∈ Bz d, Fz w Pw (M, t) = Zt M.toExtMetric w Pw := by
  refine le_antisymm (le_iInf₂ fun x y => le_iInf fun h => ?_) (le_iInf₂ fun t ht => ?_)
  · obtain ⟨hx, hy, h⟩ := h
    have h1 : 0 < (y 0 - x 0) ^ Pw := Real.rpow_pos_of_pos (sub_pos.2 h) _
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h1).ne') (Or.inl ENNReal.ofReal_ne_top), ← wdist_eq_iInf_codes hw (M, (x, y)) hM]
    refine le_iInf₂ fun t ht => ?_
    have e : rec' (M, t) = ((M, (x, y)), t) := by rw [rec']; simp only; rw [ht.2.2.1, ht.2.2.2]
    have ht' : (M, t) ∈ Bz d := by
      change rec' (M, t) ∈ codesIn (Metric.ball 0 1) ∩ {q | q.1.2.1 0 < q.1.2.2 0}
      rw [e]; exact ⟨ht, h⟩
    refine ENNReal.mul_le_of_le_div ((iInf₂_le t ht').trans (le_of_eq ?_))
    rw [Fz, e]
    have h2 : t.1 0 = x := ht.2.2.1
    have h3 : t.1 1 = y := ht.2.2.2
    simp only [h2, h3]
  · obtain ⟨h1, h2⟩ := ht
    refine (iInf₂_le_of_le (t.1 0) (t.1 1) (iInf_le_of_le ⟨h1.2.1 0, h1.2.1 1, h2⟩ le_rfl)).trans (ENNReal.div_le_div_right ?_ _)
    exact (wdist_eq_iInf_codes hw (M, (t.1 0, t.1 1)) hM).symm.trans_le (iInf₂_le t h1)

/-- **`Z` of a random metric is a.e. measurable.** -/
theorem aemeasurable_Zt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) {D : Ω → LSCMetric (Space d)} (hD : AEMeasurable D P) (hreg : ∀ᵐ ω ∂P, Reg (D ω).toExtMetric) :
    AEMeasurable (fun ω => Zt (D ω).toExtMetric w Pw) P :=
  (aemeasurable_iInf_exists hD measurableSet_Bz (measurable_Fz hw Pw)).congr (hreg.mono fun ω h => Zt_eq_iInf hw Pw (D ω) h)

variable {K : NoiseKernel d}

theorem aemeasurable_Zt_nf (hd : 2 ≤ d) {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) (ν : Nm d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    AEMeasurable (fun ω => Zt (D (nf S ν ω)).toExtMetric w Pw) P := by
  have := S.isProbabilityMeasure
  have h := P4.isAdmissible_nf hd S ν
  exact aemeasurable_Zt hw Pw (hD.measurable.comp h.1).aemeasurable (A7.ae_reg hD P _ h)

/-! ### One law for all noises -/

theorem map_nf (hd : 2 ≤ d) (η : PinDensity (Space d)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : P.map (nf S (.pin η)) = Nrm.law η := by
  have := S.isProbabilityMeasure
  exact B9.map_pinF η (A2.isSpherePinnedField_h hd S).field 0 one_pos

/-- **An expectation of a function of the field pinned by `η` is an expectation for the law `Nrm.law η`.** -/
theorem integral_nf (hd : 2 ≤ d) {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) (η : PinDensity (Space d)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∫ ω, Real.log (Zt (D (nf S (.pin η) ω)).toExtMetric w Pw).toReal ∂P = ∫ g, Real.log (Zt (D g).toExtMetric w Pw).toReal ∂(Nrm.law η) := by
  have hd1 : 1 ≤ d := by omega
  have := Nrm.isProb_law hd1 η
  have hid : AllChargeCovariance.IsAdmissible (E := Space d) id (Nrm.law η) := ST.isAdmissible_of_field (Nrm.pinned_law hd1 η).field
  have h1 : AEMeasurable (fun g => Zt (D g).toExtMetric w Pw) (Nrm.law η) := aemeasurable_Zt hw Pw hD.measurable.aemeasurable (A7.ae_reg hD (Nrm.law η) id hid)
  have h2 : AEStronglyMeasurable (fun g => Real.log (Zt (D g).toExtMetric w Pw).toReal) (P.map (nf S (.pin η))) := by
    rw [map_nf hd η S]; exact (Real.measurable_log.comp_aemeasurable h1.ennreal_toReal).aestronglyMeasurable
  rw [← map_nf hd η S, integral_map (P4.isAdmissible_nf hd S (.pin η)).1.aemeasurable h2]

/-! ### The second moment -/

/-- **a second moment from exponential tails**; `Y` need not be measurable, `B` depends on `C`, `c` only -/
theorem lintegral_sq_le {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (Y : Ω → ℝ),
    (∀ N : ℝ, 1 ≤ N → Off P (C * Real.exp (-(c * N))) fun ω => |Y ω| ≤ C * N) → ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
  set f : ℕ → ℝ := fun n => (C * (n + 2)) ^ 2 * (C * Real.exp (-(c * (n + 1)))) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hs : Summable f := by
    have h1 := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 hc)
    refine (h1.mul_left (C ^ 3 * Real.exp c)).congr fun n => ?_
    have e : Real.exp (-(c * (n + 1))) = Real.exp c * Real.exp (-c * ((n + 2 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hf]; simp only; rw [e]; push_cast; ring
  refine ⟨C ^ 2 + ∑' n, f n, add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg hf0), fun {Ω _ P} _ Y hY => ?_⟩
  let A : ℕ → Set Ω := fun n => toMeasurable P {ω | ¬ |Y ω| ≤ C * (n + 1)}
  have hA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_toMeasurable _ _
  have hpt : ∀ ω, ENNReal.ofReal (Y ω ^ 2) ≤ ENNReal.ofReal (C ^ 2) + ∑' n, (A n).indicator (fun _ => ENNReal.ofReal ((C * (n + 2)) ^ 2)) ω := fun ω => by
    by_cases h : |Y ω| ≤ C
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      rw [← sq_abs]; gcongr
    have hex : ∃ n : ℕ, |Y ω| ≤ C * (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_ge (|Y ω| / C)
      exact ⟨n, by rw [div_le_iff₀ hC] at hn; nlinarith⟩
    classical
    set m := Nat.find hex with hm
    have hm0 : m ≠ 0 := fun h0 => h (by have h1 := Nat.find_spec hex; rw [← hm, h0] at h1; simpa using h1)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have h1 : ω ∈ A n := subset_toMeasurable P _ (Nat.find_min hex (show n < Nat.find hex by omega))
    have h2 : |Y ω| ≤ C * (n + 2) := by have h3 := Nat.find_spec hex; rw [← hm, hn] at h3; push_cast at h3; linarith
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
    rw [indicator_of_mem h1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]; gcongr
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_tsum fun n => (measurable_const.indicator (hA n)).aemeasurable, ENNReal.ofReal_add (by positivity) (tsum_nonneg hf0), ENNReal.ofReal_tsum_of_nonneg hf0 hs]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
  rw [lintegral_indicator_const (hA n), measure_toMeasurable, hf, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (hY (n + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))

/-- the logarithm of a number between `e^{-E}` and `e^E` -/
theorem abs_log_le {z : ℝ≥0∞} {E : ℝ} (h1 : ENNReal.ofReal (Real.exp (-E)) ≤ z) (h2 : z ≤ ENNReal.ofReal (Real.exp E)) : |Real.log z.toReal| ≤ E := by
  have hz : z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hz).1 h1
  have h4 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h2
  have h5 : 0 < z.toReal := (Real.exp_pos _).trans_le h3
  exact abs_le.2 ⟨(Real.le_log_iff_exp_le h5).2 h3, (Real.log_le_iff_le_exp h5).2 h4⟩

/-! ### The data of (4.8) -/

omit [NeZero d] in
/-- a smooth probability density with support in the unit ball -/
theorem exists_pin_ball : ∃ η : PinDensity (Space d), tsupport η.toFun ⊆ Metric.ball 0 1 := by
  let φ : ContDiffBump (0 : Space d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := φ.contDiff
  have hpos : 0 < ∫ x, φ x := φ.integral_pos
  refine ⟨⟨⟨fun x => (∫ y, φ y)⁻¹ * φ x, contDiff_const.mul hf, φ.hasCompactSupport.mul_left, fun _ _ => mem_univ _⟩, fun x => mul_nonneg (inv_nonneg.2 hpos.le) φ.nonneg, ?_⟩, ?_⟩
  · change ∫ x, (∫ y, φ y)⁻¹ * φ x = 1
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · refine (tsupport_mul_subset_right (f := fun _ : Space d => (∫ y, φ y)⁻¹) (g := φ)).trans ?_
    rw [φ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)

/-- **the data of (4.8) exist**: `Skel.StD7w`, no hypothesis -/
theorem main_w (d : ℕ) [NeZero d] : StD7w d := fun b₁ hb => by
  obtain ⟨w, h1, h2⟩ := A6.exists_weight_ball (0 : Space d) one_pos (show 0 ≤ b₁ + 3 by linarith) (isCompact_closedBall 0 (1 / 2)) (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨η, hη⟩ := exists_pin_ball (d := d)
  exact ⟨w, b₁ + 2, b₁ + 3, η, h1, fun x y h => h2 x y (by simpa using h), by linarith, by linarith, hη⟩

end ChargeContinuity.D7
