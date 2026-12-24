import ChargeContinuity.D9Loc
import ChargeContinuity.D9Geo

/-!
# `StD9`, part 3: probabilities

* `exists_uniform`: one constant for finitely many rotations.
* `pin_tail`: the pins of all trials are `≤ M(k+1)`.
* `transfer_trial`: what holds for the field pinned by `η` (for one standard Borel noise) holds for the field of every trial, for every noise. No measurability is asked.
* `success`: at least one of `J` separated trials has `Z_s ≤ c Z_t`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D9
variable {d : ℕ}

theorem exists_uniform {ι : Type*} (s : Finset ι) {Q : ι → ℝ → Prop} (hm : ∀ i C C', C ≤ C' → Q i C → Q i C') (h : ∀ i ∈ s, ∃ C, Q i C) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ s, Q i C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨C, hC, h1⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨C', h2⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨max C C', hC.trans (le_max_left _ _), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hm _ _ _ (le_max_right _ _) h2
    · exact hm _ _ _ (le_max_left _ _) (h1 j hj)

theorem loc_compl {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} (h : Sep.Loc P m E) : Sep.Loc P m Eᶜ :=
  let ⟨F, h1, h2⟩ := h; ⟨Fᶜ, h1.compl, h2.compl⟩

variable [NeZero d] {K : NoiseKernel d}

/-! ### The pins -/

theorem nf_tail (hd : 2 ≤ d) (ν : Nm d) (φ : PinDensity (Space d)) (R : ℝ) {p : ℝ} (hp : 0 < p) : ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
    Off P p fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R, |smoothAvg φ (nf S ν ω) k x| ≤ M * (k + 1) := by
  cases ν with
  | sph => exact avg_tail K hd φ R hp
  | pin η =>
    obtain ⟨M₁, hM₁, h₁⟩ := avg_tail K hd φ R (half_pos hp)
    obtain ⟨M₂, hM₂, h₂⟩ := avg_tail K hd η 0 (half_pos hp)
    refine ⟨M₁ + M₂, by positivity, fun S k => (((h₁ S k).and (h₂ S 0) (half_pos hp).le (half_pos hp).le).le (add_halves p).le).mono fun ω h x hx => ?_⟩
    have e := avg_pinF η φ (S.h ω) 0 0 k x
    rw [pinM_avg, msh_zero, zero_add, zero_add, one_smul] at e
    change |smoothAvg φ (pinF η (S.h ω) 0 1) k x| ≤ _
    rw [e]
    have h1 := h.1 x hx
    have h2 := h.2 0 (by simp)
    have h3 : M₂ * ((0 : ℕ) + 1) ≤ M₂ * (k + 1) := by push_cast; gcongr; exact k.cast_nonneg
    have h4 := abs_sub (smoothAvg φ (S.h ω) k x) (smoothAvg η (S.h ω) 0 0)
    linarith

theorem pin_tail (hd : 2 ≤ d) (ν : Nm d) (η : PinDensity (Space d)) (𝒪 : Finset (Space d ≃ₗᵢ[ℝ] Space d)) (R : ℝ) {p : ℝ} (hp : 0 < p) : ∃ M : ℝ, 1 ≤ M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
    Off P p fun ω => ∀ O ∈ 𝒪, ∀ x ∈ Metric.closedBall (0 : Space d) R, |pinM η (rotF O (nf S ν ω)) x (msh k)| ≤ M * (k + 1) := by
  have hn : (0 : ℝ) < 𝒪.card + 1 := by positivity
  have hp' : 0 < p / (𝒪.card + 1) := by positivity
  obtain ⟨M, hM, h⟩ := exists_uniform 𝒪 (Q := fun O M => ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
      Off P (p / (𝒪.card + 1)) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R, |smoothAvg (rotP O.symm η) (nf S ν ω) k x| ≤ M * (k + 1))
    (fun O C C' hC h {Ω _ P} S k => (h S k).mono fun ω h1 x hx => (h1 x hx).trans (by gcongr))
    fun O _ => let ⟨M, _, h⟩ := nf_tail hd ν (rotP O.symm η) R hp'; ⟨M, h⟩
  refine ⟨M, hM, fun S k => ((off_finset 𝒪 fun O hO => h O hO S k).le ?_).mono fun ω h1 O hO x hx => ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
  · rw [pinM_avg, ← rotP_symm O η, avg_rotF]
    refine h1 O hO _ ?_
    rw [mem_closedBall_zero_iff, O.norm_map]; exact mem_closedBall_zero_iff.1 hx

/-! ### Transfer to the trials -/

section Trial
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the field of a trial has the law of the field pinned by `η` -/
theorem map_trial (hd : 2 ≤ d) (S : Setup K P) (ν : Nm d) (η : PinDensity (Space d)) (O : Space d ≃ₗᵢ[ℝ] Space d) (o : Space d) {r : ℝ} (hr : 0 < r) :
    P.map (fun ω => pinF η (rotF O (nf S ν ω)) o r) = Nrm.law η := B9.map_pinF η (field_rotF (field_nf hd S ν) O) o hr

theorem transfer_trial (hd : 2 ≤ d) {Ω₀ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀) (S : Setup K P) (ν : Nm d) (η : PinDensity (Space d)) (O : Space d ≃ₗᵢ[ℝ] Space d) (o : Space d) {r : ℝ} (hr : 0 < r)
    {Q : Distr d → Prop} {p : ℝ} (h : Off P₀ p fun ω => Q (nf S₀ (.pin η) ω)) : Off P p fun ω => Q (pinF η (rotF O (nf S ν ω)) o r) := by
  have := S₀.isProbabilityMeasure
  have : StandardBorelSpace (Distr d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := ⊤)
  exact C11.off_transfer (Q := Q) measurableSet_diagonal (field_nf hd S₀ (.pin η)).measurable (field_pinF η (field_rotF (field_nf hd S ν) O) o hr).measurable
    ((map_trial hd S ν η O o hr).trans (D7.map_nf hd η S₀).symm) h

/-! ### One success -/

/-- **One of `J` separated trials succeeds.** `C₀` is the constant of `Sep.lemma12_balls`. -/
theorem success (hd : 2 ≤ d) {C₀ : ℝ} (h12 : ∀ {ι : Type} [Fintype ι] (r A : ℝ) (z : ι → Space d), 0 < r → C₀ * √(Fintype.card ι) ≤ A → (∀ i j, i ≠ j → A * r ≤ ‖z i - z j‖) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HigherDimLQGMetric.DistRd d}, HigherDimLQGMetric.IsWholeSpaceLGF h P → ∀ E : ι → Set Ω, (∀ i, Sep.Loc P (restrictionSigma h (Metric.closedBall (z i) r)) (E i)) →
        P.real (⋂ i, E i) ≤ ∏ i, P.real (E i) ^ (1 / 2 : ℝ))
    {s t χs χt : ℝ} {Ds Dt : Distr d → LSCMetric (Space d)} (hs : IsMetricAssignment K s χs Ds) (ht : IsMetricAssignment K t χt Dt) {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) (c : ℝ≥0∞)
    {η : PinDensity (Space d)} (hη : tsupport η.toFun ⊆ Metric.ball 0 1) {Ω₀ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀) {q p : ℝ} (hq : q ≤ 1)
    (hq' : ENNReal.ofReal q ≤ P₀ {ω | Zt (Ds (nf S₀ (.pin η) ω)).toExtMetric w Pw ≤ c * Zt (Dt (nf S₀ (.pin η) ω)).toExtMetric w Pw}) (hp : 0 < p) {J : ℕ} (hJ : Real.log (1 / p) ≤ q * J / 2)
    (S : Setup K P) (ν : Nm d) (O : Space d ≃ₗᵢ[ℝ] Space d) (o : Fin J → Space d) {r : ℝ} (hr : 0 < r) (ho : ∀ l l', l ≠ l' → (C₀ * √J + 3) * r ≤ ‖o l - o l'‖) :
    Off P p fun ω => ∃ l, Zt (Ds (pinF η (rotF O (nf S ν ω)) (o l) r)).toExtMetric w Pw ≤ c * Zt (Dt (pinF η (rotF O (nf S ν ω)) (o l) r)).toExtMetric w Pw := by
  have := S.isProbabilityMeasure
  have := S₀.isProbabilityMeasure
  have hF := field_rotF (field_nf hd S ν) O
  have h1 : Off P₀ (1 - q) fun ω => Zt (Ds (nf S₀ (.pin η) ω)).toExtMetric w Pw ≤ c * Zt (Dt (nf S₀ (.pin η) ω)).toExtMetric w Pw := by
    let A : Set Ω₀ := {ω | Zt (Ds (nf S₀ (.pin η) ω)).toExtMetric w Pw ≤ c * Zt (Dt (nf S₀ (.pin η) ω)).toExtMetric w Pw}
    have hm : NullMeasurableSet A P₀ :=
      nullMeasurableSet_le (D7.aemeasurable_Zt_nf hd hs hw Pw _ S₀) ((D7.aemeasurable_Zt_nf hd ht hw Pw _ S₀).const_mul c)
    change P₀ Aᶜ ≤ _
    rw [prob_compl_eq_one_sub₀ hm]
    refine (tsub_le_tsub_left hq' 1).trans ?_
    rcases le_total 0 q with h0 | h0
    · rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
    · rw [ENNReal.ofReal_of_nonpos h0, tsub_zero]; exact ENNReal.one_le_ofReal.2 (by linarith)
  let E : Fin J → Set Ω := fun l => {ω | Zt (Ds (pinF η (rotF O (nf S ν ω)) (o l) r)).toExtMetric w Pw ≤ c * Zt (Dt (pinF η (rotF O (nf S ν ω)) (o l) r)).toExtMetric w Pw}ᶜ
  have hE : ∀ l, P.real (E l) ≤ 1 - q := fun l =>
    (transfer_trial hd S₀ S ν η O (o l) hr (Q := fun g => Zt (Ds g).toExtMetric w Pw ≤ c * Zt (Dt g).toExtMetric w Pw) h1).real (by linarith)
  have h2 := h12 (ι := Fin J) r (C₀ * √J + 3) o hr (by rw [Fintype.card_fin]; linarith) ho (h := fun ω => rotF O (nf S ν ω)) ((AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ P).1 hF) E
    fun l => loc_compl (loc_event hs ht hw Pw c P (ST.isAdmissible_of_field hF) hη (o l) hr)
  have h3 : P.real (⋂ l, E l) ≤ p := by
    refine h2.trans ((Finset.prod_le_prod₀ (fun l _ => Real.rpow_nonneg measureReal_nonneg _) fun l _ => Real.rpow_le_rpow measureReal_nonneg (hE l) (by norm_num)).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact DSeam.trial_count hq hp hJ
  rw [Off, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun ω hω => ?_) h3)
  exact mem_iInter.2 fun l h4 => hω ⟨l, h4⟩

end Trial

end ChargeContinuity.D9
