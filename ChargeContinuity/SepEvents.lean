import ChargeContinuity.SepWindows
import PositiveQMetric.Field.AnnularBlock

/-!
# Separated observations: functions, events, and the number of failures (Lemma 1.2, (1.9))

`BlockBound P m K`: `E ∏ F i ≤ ∏ (E (F i)^K)^{1/K}` for `[0,1]`-valued `F i`, measurable for the `σ`-algebra `m i`. For separated windows it holds with `m i = restrictionSigma h (U i)`, the restriction of the field to `U i` modulo constants (`WindowsSep.blockBound`).
All forms used in the paper follow from it, for events which are almost surely equal to events of `m i` (`Loc`):

* `BlockBound.inter_le`: `P (⋂ i ∈ I, E i) ≤ ∏ i ∈ I, P (E i)^{1/K}`, that is (1.9) for `K = 2`;
* `BlockBound.count_le`: if `P (E i) ≤ q`, then `P (at least k of the N events occur) ≤ C(N,k) q^{k/K}`, for every real `k ≥ 0` at most `2^N q^{k/K}`;
* `BlockBound.lintegral_le`: nonnegative functions, infinite values of the integrals allowed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open PositiveQMetric (restrictionSigma restrictionSigma_le_ambient)
open scoped ENNReal

namespace ChargeContinuity.Sep

variable {Ω : Type*} {ι : Type*} [Fintype ι]

/-- The inequality for blocks with exponent `K`, for functions with values in `[0,1]`. -/
def BlockBound [MeasurableSpace Ω] (P : Measure Ω) (m : ι → MeasurableSpace Ω) (K : ℝ) : Prop :=
  ∀ F : ι → Ω → ℝ, (∀ i, Measurable[m i] (F i)) → (∀ i ω, 0 ≤ F i ω) → (∀ i ω, F i ω ≤ 1) → ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ K ∂P) ^ K⁻¹

/-- `E` is almost surely equal to an event of `m`. -/
def Loc [MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω) (E : Set Ω) : Prop := ∃ F : Set Ω, MeasurableSet[m] F ∧ E =ᵐ[P] F

section Events
variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ι → MeasurableSpace Ω} {K : ℝ}

/-- **(1.9)**, for the events with indices in `I`. -/
theorem BlockBound.inter_le (h : BlockBound P m K) (hm : ∀ i, m i ≤ mΩ) (hK : 0 < K) {E : ι → Set Ω} (I : Finset ι) (hE : ∀ i ∈ I, Loc P (m i) (E i)) :
    P.real (⋂ i ∈ I, E i) ≤ ∏ i ∈ I, P.real (E i) ^ K⁻¹ := by
  classical
  have h0 : ∀ i, ∃ F : Set Ω, MeasurableSet[m i] F ∧ (i ∈ I → E i =ᵐ[P] F) ∧ (i ∉ I → F = univ) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨F, h1, h2⟩ := hE i hi
      exact ⟨F, h1, fun _ => h2, fun h => absurd hi h⟩
    · exact ⟨univ, @MeasurableSet.univ _ (m i), fun h => absurd h hi, fun _ => rfl⟩
  choose F hF hFE hFu using h0
  have h1 := h (fun i => (F i).indicator fun _ => 1) (fun i => (@measurable_const _ _ _ (m i) _).indicator (hF i))
    (fun i ω => indicator_nonneg (fun _ _ => zero_le_one) _) (fun i ω => indicator_le_self' (fun _ _ => zero_le_one) ω |>.trans le_rfl)
  have hl : ∀ ω, ∏ i, (F i).indicator (fun _ => (1 : ℝ)) ω = (⋂ i, F i).indicator (fun _ => 1) ω := by
    intro ω
    by_cases hω : ω ∈ ⋂ i, F i
    · rw [indicator_of_mem hω]
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (mem_iInter.1 hω i) _
    · rw [indicator_of_notMem hω]
      obtain ⟨i, hi⟩ := not_forall.1 (fun h => hω (mem_iInter.2 h))
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  have hr : ∀ i, ∫ ω, (F i).indicator (fun _ => (1 : ℝ)) ω ^ K ∂P = P.real (F i) := by
    intro i
    have : (fun ω => (F i).indicator (fun _ => (1 : ℝ)) ω ^ K) = (F i).indicator fun _ => 1 := by
      funext ω
      by_cases hω : ω ∈ F i <;> simp [hω, hK.ne']
    rw [this, integral_indicator_const _ (hm i _ (hF i)), smul_eq_mul, mul_one]
  simp only [hl, hr] at h1
  rw [integral_indicator_const _ (MeasurableSet.iInter fun i => hm i _ (hF i)), smul_eq_mul, mul_one] at h1
  have e1 : P.real (⋂ i ∈ I, E i) = P.real (⋂ i, F i) := by
    apply measureReal_congr
    have h2 : ∀ᵐ ω ∂P, ∀ i : I, (ω ∈ E i ↔ ω ∈ F i) := ae_all_iff.2 fun i => (hFE i i.2).mem_iff
    filter_upwards [h2] with ω hω
    apply propext
    change ω ∈ ⋂ i ∈ I, E i ↔ ω ∈ ⋂ i, F i
    simp only [mem_iInter]
    constructor
    · intro h3 i
      by_cases hi : i ∈ I
      · exact (hω ⟨i, hi⟩).1 (h3 i hi)
      · rw [hFu i hi]; trivial
    · exact fun h3 i hi => (hω ⟨i, hi⟩).2 (h3 i)
  have e2 : ∏ i, P.real (F i) ^ K⁻¹ = ∏ i ∈ I, P.real (E i) ^ K⁻¹ := by
    rw [← Finset.prod_subset (Finset.subset_univ I) fun i _ hi => by rw [hFu i hi]; simp]
    exact Finset.prod_congr rfl fun i hi => by rw [measureReal_congr (hFE i hi)]
  rw [e1, ← e2]; exact h1

/-- all of the events in `I` fail -/
theorem BlockBound.inter_le_pow (h : BlockBound P m K) (hm : ∀ i, m i ≤ mΩ) (hK : 0 < K) {E : ι → Set Ω} (I : Finset ι) (hE : ∀ i ∈ I, Loc P (m i) (E i))
    {q : ℝ} (hq : ∀ i ∈ I, P.real (E i) ≤ q) (hq0 : 0 ≤ q) : P.real (⋂ i ∈ I, E i) ≤ q ^ ((I.card : ℝ) / K) := by
  refine (h.inter_le hm hK I hE).trans ?_
  calc _ ≤ ∏ i ∈ I, q ^ K⁻¹ := Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg measureReal_nonneg _) fun i hi => Real.rpow_le_rpow measureReal_nonneg (hq i hi) (inv_nonneg.2 hK.le)
    _ = _ := by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
      congr 1; rw [inv_mul_eq_div]

open Classical in
/-- **At least `k` of the events occur**, with the binomial coefficient. -/
theorem BlockBound.count_le (h : BlockBound P m K) (hm : ∀ i, m i ≤ mΩ) (hK : 0 < K) {E : ι → Set Ω} (hE : ∀ i, Loc P (m i) (E i))
    {q : ℝ} (hq : ∀ i, P.real (E i) ≤ q) (hq0 : 0 ≤ q) (k : ℕ) :
    P.real {ω | k ≤ (Finset.univ.filter fun i => ω ∈ E i).card} ≤ (Fintype.card ι).choose k * q ^ ((k : ℝ) / K) := by
  have hcov : {ω | k ≤ (Finset.univ.filter fun i => ω ∈ E i).card} ⊆ ⋃ I ∈ (Finset.univ : Finset ι).powersetCard k, ⋂ i ∈ I, E i := by
    intro ω hω
    obtain ⟨I, hI, hIk⟩ := Finset.exists_subset_card_eq (show k ≤ (Finset.univ.filter fun i => ω ∈ E i).card from hω)
    refine mem_iUnion₂.2 ⟨I, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hIk⟩, mem_iInter₂.2 fun i hi => (Finset.mem_filter.1 (hI hi)).2⟩
  calc _ ≤ P.real (⋃ I ∈ (Finset.univ : Finset ι).powersetCard k, ⋂ i ∈ I, E i) := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ I ∈ (Finset.univ : Finset ι).powersetCard k, P.real (⋂ i ∈ I, E i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ I ∈ (Finset.univ : Finset ι).powersetCard k, q ^ ((k : ℝ) / K) := Finset.sum_le_sum fun I hI => by
        have := h.inter_le_pow hm hK I (fun i _ => hE i) (fun i _ => hq i) hq0
        rwa [(Finset.mem_powersetCard.1 hI).2] at this
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

open Classical in
/-- **At least `s` of the `N` events occur**, `s ≥ 0` real: probability at most `2^N q^{s/K}`. -/
theorem BlockBound.count_le_two_pow (h : BlockBound P m K) (hm : ∀ i, m i ≤ mΩ) (hK : 0 < K) {E : ι → Set Ω} (hE : ∀ i, Loc P (m i) (E i))
    {q : ℝ} (hq : ∀ i, P.real (E i) ≤ q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ)} ≤ 2 ^ Fintype.card ι * q ^ (s / K) := by
  have e : {ω | s ≤ ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ)} = {ω | ⌈s⌉₊ ≤ (Finset.univ.filter fun i => ω ∈ E i).card} := by
    ext ω; simp only [mem_ofPred_eq, Nat.ceil_le]
  rw [e]
  refine (h.count_le hm hK hE hq hq0 _).trans ?_
  have h1 : (((Fintype.card ι).choose ⌈s⌉₊ : ℕ) : ℝ) ≤ 2 ^ Fintype.card ι := by exact_mod_cast Nat.choose_le_two_pow _ _
  refine mul_le_mul h1 ?_ (Real.rpow_nonneg hq0 _) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 (by positivity) (div_le_div_of_nonneg_right (Nat.le_ceil s) hK.le)

end Events

section Field
variable {d : ℕ} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {U : ι → Set (Rd d)} {K : ℝ}

omit [IsProbabilityMeasure P] in
theorem span_pair (hh : IsWholeSpaceLGF h P) (V : Set (Rd d)) {v : Lp ℝ 2 P}
    (hv : v ∈ Submodule.span ℝ (lgfPairLp hh '' {φ | tsupport φ.1 ⊆ V})) : ∃ φ : TestRd0 d, tsupport φ.1 ⊆ V ∧ lgfPairLp hh φ = v := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨φ, h1, h2⟩ := hv; exact ⟨φ, h1, h2⟩
  | zero => exact ⟨testRd0Zero, by change tsupport (0 : Rd d → ℝ) ⊆ V; simp, lgfPairLp_zero hh⟩
  | add v w _ _ hv hw =>
    obtain ⟨φ, h1, h2⟩ := hv
    obtain ⟨ψ, h3, h4⟩ := hw
    refine ⟨testRd0Add φ ψ, (tsupport_add (φ.1 : Rd d → ℝ) (ψ.1 : Rd d → ℝ)).trans (union_subset h1 h3), ?_⟩
    rw [lgfPairLp_add, h2, h4]
  | smul c v _ hv =>
    obtain ⟨φ, h1, h2⟩ := hv
    refine ⟨testRd0Smul c φ, (closure_mono (Function.support_const_smul_subset c (φ.1 : Rd d → ℝ))).trans h1, ?_⟩
    rw [lgfPairLp_smul, h2]

/-- **Lemma 1.2 for functions with values in `[0,1]`.** -/
theorem WindowsSep.blockBound (hU : WindowsSep U K) (hK : 1 ≤ K) (hh : IsWholeSpaceLGF h P) : BlockBound P (fun i => restrictionSigma h (U i)) K := by
  intro F hF h0 h1
  refine block_holder (Y := fun (φ : TestRd0 d) ω => h ω φ.1) hh.gaussian hh.centered (fun φ => (measurable_distOn_apply φ.1).comp hh.measurable)
    (fun φ => (hh.gaussian.hasGaussianLaw_eval φ).memLp_two) (B := fun i => {φ | tsupport φ.1 ⊆ U i}) hK ?_ hF h0 h1
  intro v hv
  choose φ hφ hφv using fun i => span_pair hh (U i) (hv i)
  have e : ∀ i j, inner ℝ (v i) (v j) = logCovRd (φ i).1 (φ j).1 := fun i j => by rw [← hφv, ← hφv, lgfPairLp_inner_eq]
  have e1 : ‖∑ i, v i‖ ^ 2 = ∑ i, ∑ j, logCovRd (φ i).1 (φ j).1 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, e]
  have e2 : ∀ i, ‖v i‖ ^ 2 = logCovRd (φ i).1 (φ i).1 := fun i => by rw [← real_inner_self_eq_norm_sq, e]
  rw [e1]; simp only [e2]
  exact hU φ hφ

end Field

section Nonneg
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ι → MeasurableSpace Ω} {K : ℝ}

/-- nonnegative functions, with extended integrals -/
theorem BlockBound.lintegral_le (h : BlockBound P m K) (hm : ∀ i, m i ≤ mΩ) (hK : 0 < K) {F : ι → Ω → ℝ} (hF : ∀ i, Measurable[m i] (F i)) (hF0 : ∀ i ω, 0 ≤ F i ω) :
    ∫⁻ ω, ENNReal.ofReal (∏ i, F i ω) ∂P ≤ ∏ i, (∫⁻ ω, ENNReal.ofReal (F i ω) ^ K ∂P) ^ K⁻¹ := by
  let e := (Fintype.equivFin ι).symm
  have h1 := PositiveQMetric.blockBound_nonnegative P (fun i => m (e i)) (fun i => hm _) hK (fun G hG hG01 => by
    have h2 := h (fun i => G (e.symm i)) (fun i => by have h3 := hG (e.symm i); rwa [e.apply_symm_apply] at h3) (fun i ω => (hG01 _ ω).1) (fun i ω => (hG01 _ ω).2)
    simpa only [← Equiv.prod_comp e, Equiv.symm_apply_apply] using h2) (fun i => F (e i)) (fun i => hF _) (fun i => hF0 _)
  have e1 : ∀ ω, ∏ i, F (e i) ω = ∏ i, F i ω := fun ω => Equiv.prod_comp e fun i => F i ω
  simp only [e1] at h1
  exact h1.trans_eq (Equiv.prod_comp e fun i => (∫⁻ ω, ENNReal.ofReal (F i ω) ^ K ∂P) ^ K⁻¹)

end Nonneg

end ChargeContinuity.Sep
