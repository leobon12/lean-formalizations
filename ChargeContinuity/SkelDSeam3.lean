import ChargeContinuity.SkelDSeam
import ChargeContinuity.SkelSScal

/-!
# Derivations between the steps of Section 4: the change of units, `StD7`(b) → `StD7`(c)

`isWork_scal`: the standing hypothesis for `κ_t D_t`; `Zt_scal`: `Z(cM) = cZ(M)`; `stD7c_of`: `StD7`(c) from `StD7`(a), (b) and two facts of other parts, named as hypotheses:
* `hF`: Definition 1.1 is invariant under deterministic factors (`StA4u` (i));
* `hL`: `E log Z_t` is the same for all noises (the field pinned by `η` has one law, `A2.isPinnedField_pinO`, and `D_t` is Borel; `Z_t` is null-measurable by `StA5`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist PosReal smulMet smulMet_apply)
open NonposCharge.Proofs (len_smulMet arclengthMeasure_smulMet internalEDist_smulMet)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.DSeam

variable {d : ℕ}

theorem toExt_scal {c : ℝ} (hc : 0 < c) (D : LSCMetric (Space d)) : (scal c D).toExtMetric = smulMet ⟨c, hc⟩ D.toExtMetric := by
  rw [SkelS.scal_eq hc]; exact ExtMetric.ext fun q => (smulMet_apply ⟨c, hc⟩ D.toExtMetric q.1 q.2).symm

theorem intDist_smul (c : PosReal) (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : intDist (smulMet c D) U x y = ENNReal.ofReal c * intDist D U x y := internalEDist_smulMet c D U x y

theorem isPath_smul (c : PosReal) (D : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) : IsPath (smulMet c D) P u v ↔ IsPath D P u v := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  constructor
  · exact fun h => ⟨⟨h.curve.1, (NonposCharge.Proofs.Nor.continuous_from_smulMet c D).comp_continuousOn h.curve.2⟩, fun h1 => h.finite (by rw [len_smulMet, h1, ENNReal.mul_top hc])⟩
  · exact fun h => ⟨⟨h.curve.1, (NonposCharge.Proofs.Nor.continuous_to_smulMet c D).comp_continuousOn h.curve.2⟩, by rw [len_smulMet]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite⟩

theorem wlen_smul (c : PosReal) (D : ExtMetric (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u v : ℝ) : wlen (smulMet c D) w P u v = ENNReal.ofReal c * wlen D w P u v := by
  by_cases h : IsPath D P u v
  · have h' := (isPath_smul c D P u v).2 h
    rw [wlen, wlen, dite_eq_left h, dite_eq_left h', NonposCharge.arcIntegral, NonposCharge.arcIntegral, arclengthMeasure_smulMet c D h.curve h.finite h'.curve h'.finite, lintegral_smul_measure]
    rfl
  · rw [wlen, wlen, dite_eq_right h, dite_eq_right fun h' => h ((isPath_smul c D P u v).1 h'), ENNReal.mul_top (ENNReal.ofReal_pos.2 c.2).ne']

theorem wdist_smul (c : PosReal) (D : ExtMetric (Space d)) (w : Space d → ℝ) (U : Set (Space d)) (x y : Space d) : wdist (smulMet c D) w U x y = ENNReal.ofReal c * wdist D w U x y := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  simp only [wdist, ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top, isPath_smul, wlen_smul]

/-- `Z(cM) = c Z(M)` -/
theorem Zt_scal [NeZero d] {c : ℝ} (hc : 0 < c) (M : LSCMetric (Space d)) (w : Space d → ℝ) (Pw : ℝ) : Zt (scal c M).toExtMetric w Pw = ENNReal.ofReal c * Zt M.toExtMetric w Pw := by
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [toExt_scal hc]
  simp only [Zt, ENNReal.mul_iInf_of_ne hc' ENNReal.ofReal_ne_top, wdist_smul, mul_div_assoc]

theorem TX_scal {c : ℝ} (hc : 0 < c) (M : LSCMetric (Space d)) : TX (scal c M).toExtMetric = ENNReal.ofReal c * TX M.toExtMetric := by
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [toExt_scal hc]
  simp only [TX, Tkt.shCross, Tkt.cross, intSetDist, ENNReal.mul_iInf_of_ne hc' ENNReal.ofReal_ne_top, intDist_smul]

variable [NeZero d] {K : NoiseKernel d}

/-- **The standing hypothesis in new units**: `κ_t ∈ [1/C,C]` on `I` changes `θ` to `θ/C` and `R` to `CR`; `p₀`, `p₁` stay. -/
theorem isWork_scal (hF : ∀ (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), IsMetricAssignment K t χ D → ∀ c : ℝ, 0 < c → IsMetricAssignment K t χ fun g => scal c (D g))
    {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {a b β θ R p₀ p₁ C : ℝ} (h : IsWork K χ D a b β θ R p₀ p₁) (hC : 1 ≤ C) {κ : ℝ → ℝ} (hκ : ∀ t, 0 < κ t) (hκ' : ∀ t ∈ Icc a b, 1 / C ≤ κ t ∧ κ t ≤ C) :
    IsWork K χ (scalF κ D) a b β (θ / C) (C * R) p₀ p₁ := by
  have hC0 : 0 < C := by linarith
  refine ⟨h.pos, h.le, fun t ht => hF t (χ t) (D t) (h.fam t ht) (κ t) (hκ t), h.beta_nonneg, h.beta_lt, h.charge, fun t ht => ?_⟩
  have h1 := h.data t ht
  refine ⟨h1.countable, h1.subset, div_pos h1.theta_pos hC0, (div_le_self h1.theta_pos.le hC).trans h1.theta_le, by nlinarith [h1.one_le_R], fun {Ω _ P} S => (h1.low S).mono fun ω hω s hs => ?_, fun {Ω _ P} S k' i' he => ?_⟩
  · obtain rfl := mem_singleton_iff.1 hs
    change _ ≤ TX (scal (κ s) (D s (S.Hfine ω))).toExtMetric
    rw [TX_scal (hκ s), show θ / C = 1 / C * θ by ring, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hκ' s ht).1) (hω s hs)
  · refine (lintegral_mono fun ω => measure_mono fun q hq => ?_).trans (h1.up S k' i' he)
    obtain ⟨s, hs, hq⟩ := hq
    obtain rfl := mem_singleton_iff.1 hs
    refine ⟨s, rfl, not_le.1 fun h2 => not_le.2 hq ?_⟩
    have e : ecost S χ (scalF κ D) (L0 d) s 0 0 q.1 q.2 ω = ENNReal.ofReal (κ s) * ecost S χ D (L0 d) s 0 0 q.1 q.2 ω := by
      unfold ecost scalF
      rw [toExt_scal (hκ s), intDist_smul]; exact mul_left_comm _ _ _
    rw [e, ENNReal.ofReal_mul hC0.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hκ' s ht).2) h2

/-- **`StD7`(c) from `StD7`(a), (b)**; `κ_t = exp(-E log Z_t)` on `I`, `C = e^{1+C₂}`, `C₂` the bound of the second moment. -/
theorem stD7c_of (h7 : StD7 d) (hF : ∀ (K : NoiseKernel d) (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), IsMetricAssignment K t χ D → ∀ c : ℝ, 0 < c → IsMetricAssignment K t χ fun g => scal c (D g))
    (hL : ∀ (K : NoiseKernel d) (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), 0 < t → IsMetricAssignment K t χ D → ∀ (w : Space d → ℝ) (Pw : ℝ) (η : PinDensity (Space d)) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P'),
      ∫ ω, Real.log (Zt (D (nf S (.pin η) ω)).toExtMetric w Pw).toReal ∂P = ∫ ω, Real.log (Zt (D (nf S' (.pin η) ω)).toExtMetric w Pw).toReal ∂P') : StD7c d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := h7 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun a b Λ => ?_⟩
  obtain ⟨b₁, hb₁, h⟩ := h a b Λ
  refine ⟨b₁, hb₁, fun w Pw p η hw χ D β θ R p₀' p₁' h0 h1 hW hΛ => ?_⟩
  obtain ⟨C, c, hC, hc, h⟩ := h w Pw p η hw χ D β θ R (hW.mono h0 h1) hΛ
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), Nonempty (Setup K P)
  swap
  · refine ⟨fun _ => 1, 1, le_rfl, fun _ => one_pos, fun _ _ => by simp, isWork_scal (hF K) hW le_rfl (fun _ => one_pos) fun _ _ => by simp, fun t _ {Ω _ P} S => (hex ⟨Ω, _, P, ⟨S⟩⟩).elim⟩
  obtain ⟨Ω₀, i₀, P₀, ⟨S₀⟩⟩ := hex
  have := S₀.isProbabilityMeasure
  set m : ℝ → ℝ := fun t => ∫ ω, Real.log (Zt (D t (nf S₀ (.pin η) ω)).toExtMetric w Pw).toReal ∂P₀ with hm
  have fin : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, MemLp (fun ω => Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal) 2 P ∧ ∫ ω, Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal ^ 2 ∂P ≤ C :=
    fun {Ω _ P} S t ht => by
      have := S.isProbabilityMeasure
      obtain ⟨-, h2, h3⟩ := h S t ht
      have m1 : AEStronglyMeasurable (fun ω => Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal) P := (Real.measurable_log.comp_aemeasurable h2.ennreal_toReal).aestronglyMeasurable
      have m2 : Integrable (fun ω => Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal ^ 2) P := ⟨m1.pow 2, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]; exact h3.trans_lt ENNReal.ofReal_lt_top⟩
      refine ⟨(memLp_two_iff_integrable_sq m1).2 m2, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) (m1.pow 2)]
      exact ENNReal.toReal_le_of_le_ofReal hC.le h3
  have hmb : ∀ t ∈ Icc a b, |m t| ≤ 1 + C := fun t ht => by
    obtain ⟨m1, m2⟩ := fin S₀ t ht
    refine (abs_integral_le_integral_abs).trans ((integral_mono (m1.integrable one_le_two).abs ((integrable_const 1).add m1.integrable_sq) fun ω => ?_).trans ?_)
    · simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|Real.log (Zt (D t (nf S₀ (.pin η) ω)).toExtMetric w Pw).toReal| - 1), sq_abs (Real.log (Zt (D t (nf S₀ (.pin η) ω)).toExtMetric w Pw).toReal), abs_nonneg (Real.log (Zt (D t (nf S₀ (.pin η) ω)).toExtMetric w Pw).toReal)]
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const 1) m1.integrable_sq]; simpa using m2
  have hκ : ∀ t ∈ Icc a b, 1 / Real.exp (1 + C) ≤ Real.exp (-m t) ∧ Real.exp (-m t) ≤ Real.exp (1 + C) := fun t ht => by
    have := abs_le.1 (hmb t ht)
    rw [one_div, ← Real.exp_neg]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hC1 : 1 ≤ Real.exp (1 + C) := Real.one_le_exp (by linarith)
  refine ⟨fun t => Real.exp (-m t), Real.exp (1 + C), hC1, fun t => Real.exp_pos _, hκ, isWork_scal (hF K) hW hC1 (fun t => Real.exp_pos _) hκ, fun t ht {Ω _ P} S => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨m1, -⟩ := fin S t ht
  have ha := ae_scalar hc fun N hN => ((h S t ht).1 N hN).mono fun ω hω => ⟨hω.lower, hω.upper⟩
  have e1 : ∀ᵐ ω ∂P, Real.log (Zt (scalF (fun t => Real.exp (-m t)) D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal = -m t + Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal := by
    filter_upwards [ha] with ω hω
    rw [scalF, Zt_scal (Real.exp_pos _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos hω.1.ne' hω.2.ne).ne', Real.log_exp]
  rw [integral_congr_ae e1, integral_add (integrable_const _) (m1.integrable one_le_two), hL K t (χ t) (D t) (hW.pos_of_mem ht) (hW.fam t (hW.pos_of_mem ht)) w Pw η S S₀]
  simp [hm]

end ChargeContinuity.Skel.DSeam
