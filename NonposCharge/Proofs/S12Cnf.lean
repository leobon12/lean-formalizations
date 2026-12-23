import NonposCharge.Proofs.S12CnfC
import NonposCharge.Proofs.S12Loc
import NonposCharge.Proofs.S12Low

/-!
# Lemma 12.8 (`lem:confine`), confinement

`confinement` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

namespace Cnf12

/-- For every `i`, `2^i a_{t+i}/a_t ≤ 2` for large `t`. This is the place where `q ≤ 0` is used. -/
theorem ratio_le (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (i : ℕ) :
    ∀ᶠ t : ℝ≥0 in atTop, (2 : ℝ) ^ i * (S.a ξ (t + i) / S.a ξ t) ≤ 2 := by
  have h1 := (((local_convergence hd hξ hq).2 S i).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul ((2 : ℝ) ^ i)
  have h2 : (2 : ℝ) ^ i * (2 : ℝ) ^ (-(chi K ξ * i)) < 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_) one_lt_two
    have h3 : ξ * charge K ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.le hq
    have h4 : 1 ≤ chi K ξ := by rw [chi]; linarith
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  filter_upwards [h1.eventually_lt_const h2] with t ht
  have e : ((t : ℝ) + i).toNNReal = t + i := by
    rw [← NNReal.coe_natCast, ← NNReal.coe_add, Real.toNNReal_coe]
  simp only [Function.comp_apply, id, e, Real.toNNReal_coe] at ht
  exact ht.le

/-- With probability close to `1` one of the numbers `h_{2^i}(0)`, `i₁ ≤ i ≤ n`, is at most `-i^{1/4}`. -/
theorem no_low_value (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (i₁ : ℕ) :
    Tendsto (fun n : ℕ => P {ω | ∀ i, i₁ ≤ i → i ≤ n → ¬ sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0 ≤ -(i : ℝ) ^ (1 / 4 : ℝ)}) atTop (𝓝 0) := by
  have := S.isProbabilityMeasure
  have hm : ∀ i : ℕ, Measurable fun ω => sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0 := fun i =>
    (measurable_sphereAvg_left _ 0).comp (S.isNormalizedLGF_h hd).1.measurable
  have h1 := tendsto_measure_iInter_atTop (μ := P)
    (s := fun n : ℕ => {ω | ∀ i, i₁ ≤ i → i ≤ n → ¬ sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0 ≤ -(i : ℝ) ^ (1 / 4 : ℝ)})
    (fun n => MeasurableSet.nullMeasurableSet (by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (measurableSet_le (hm i) measurable_const).compl))
    (fun n n' hn ω hω i h1 h2 => hω i h1 (h2.trans hn)) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ n : ℕ, {ω | ∀ i, i₁ ≤ i → i ≤ n → ¬ sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0 ≤ -(i : ℝ) ^ (1 / 4 : ℝ)}) = 0 := by
    have h3 := low_values_large_scales hd S
    rw [ae_iff] at h3
    refine measure_mono_null (fun ω hω => ?_) h3
    intro h
    obtain ⟨i, hi, hlow⟩ := (frequently_atTop.1 h) i₁
    exact mem_iInter.1 hω i i hi le_rfl hlow
  rwa [h2] at h1

/-- The bound for one `m₀` which gives the limit. -/
theorem confinement_bound (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R A : ℕ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ᶠ t : ℝ≥0 in atTop, P (S.confineEvent ξ t R A ε m)ᶜ ≤ δ := by
  obtain ⟨C₁, hC₁, hcert⟩ := cert_prob hd K hξ hq
  obtain ⟨C₂, hC₂, hcut⟩ := shortcut hd hξ (charge K ξ)
  choose S' hS' using exists_large_label hd S ξ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- the choice of `i₁`
  have hsum : ∑' i : ℕ, ENNReal.ofReal (C₁ * ((i : ℝ) ^ 2)⁻¹) ≠ ∞ :=
    ((Real.summable_nat_pow_inv.2 one_lt_two).mul_left C₁).tsum_ofReal_ne_top
  have htail := ENNReal.tendsto_sum_nat_add _ hsum
  have hR : ∀ᶠ i : ℕ in atTop, (R : ℝ) ≤ (2 : ℝ) ^ i := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop _
  have hnum := ((small_connection hξ).add ((small_error C₂).mul_const (A : ℝ)))
  rw [zero_mul, add_zero] at hnum
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hcert.and (hR.and ((hnum.eventually_le_const hε).and (lam_bounds.and (htail.eventually_le_const hδ2)))))
  have htail1 := (hi₁ i₁ le_rfl).2.2.2.2
  -- the choice of `n`
  obtain ⟨n, hn⟩ := ((no_low_value hd S i₁).eventually_le_const hδ2).exists
  refine ⟨n + 3, fun m hm => ?_⟩
  have hratio : ∀ᶠ t : ℝ≥0 in atTop, ∀ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i * (S.a ξ (t + i) / S.a ξ t) ≤ 2 :=
    (Finset.eventually_all _).2 fun i _ => ratio_le hd hξ hq S i
  filter_upwards [hratio] with t ht
  set F : ℕ → Set Ω := fun i => {ω | ¬ Certified ξ (charge K ξ) (lam i) (⌊t + i⌋₊ : ℕ∞) (lev (S' i) ω) ((S' i).dTilde ξ (t + i) ω) ((S' i).dTilde ξ (t + i) ω)} with hF
  have hFP : P (⋃ k : ℕ, F (k + i₁)) ≤ δ / 2 := by
    refine (measure_iUnion_le _).trans (le_trans (ENNReal.tsum_le_tsum fun k => ?_) htail1)
    exact (hi₁ (k + i₁) (Nat.le_add_left _ _)).1 (S' (k + i₁)) (t + (k + i₁ : ℕ)) le_add_self
  have hsc : ∀ᵐ ω ∂P, ∀ i : ℕ, affMet 1 (twoPow i) 0 (S.dTilde ξ t ω) =
      smulMet (sg ξ i (sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0) (S.a ξ t) (S.a ξ (t + i))) ((S' i).dTilde ξ (t + i) ω) := ae_all_iff.2 fun i => hS' i t
  calc P (S.confineEvent ξ t R A ε m)ᶜ ≤ P ((⋃ k : ℕ, F (k + i₁)) ∪
        {ω | ∀ i, i₁ ≤ i → i ≤ n → ¬ sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0 ≤ -(i : ℝ) ^ (1 / 4 : ℝ)}) := by
        refine measure_mono_ae ?_
        filter_upwards [hsc] with ω hω hbad
        by_contra hcon
        obtain ⟨hc1, hc2⟩ := not_or.1 hcon
        refine hbad ?_
        obtain ⟨i, hi, hin, hlow⟩ : ∃ i, i₁ ≤ i ∧ i ≤ n ∧ sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0 ≤ -(i : ℝ) ^ (1 / 4 : ℝ) := by
          by_contra hno
          exact hc2 fun i h1 h2 h3 => hno ⟨i, h1, h2, h3⟩
        have hgood : Certified ξ (charge K ξ) (lam i) (⌊t + i⌋₊ : ℕ∞) (lev (S' i) ω) ((S' i).dTilde ξ (t + i) ω) ((S' i).dTilde ξ (t + i) ω) := by
          by_contra hno
          refine hc1 (mem_iUnion.2 ⟨i - i₁, ?_⟩)
          rw [Nat.sub_add_cancel hi]; exact hno
        obtain ⟨-, hRi, hεi, ⟨-, hlam⟩, -⟩ := hi₁ i hi
        have hlev : ((lam i + 20 : ℕ) : ℕ∞) ≤ (⌊t + i⌋₊ : ℕ∞) := by
          refine Nat.cast_le.2 (hlam.trans (Nat.le_floor le_add_self))
        have h1 := hcut (lam i) (lam i + 20) _ _ _ (continuous_lev (S' i) ω) (dTilde_isLocallyRegular (S' i) ξ _ ω) hgood le_rfl hlev
        have hr : ((twoPow i : PosReal) : ℝ) = (2 : ℝ) ^ i := Real.rpow_natCast 2 i
        refine confine_of_good (hω i) (by positivity) h1 (by positivity) (by rw [hr]; exact hRi) ?_ (le_trans ?_ hεi)
        · rw [hr, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
          exact pow_le_pow_right₀ one_le_two (by omega)
        · rw [coe_sg (S.a_pos hξ _) (S.a_pos hξ _)]
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
          exact mul_le_mul (ht i (Finset.mem_range.2 (by omega))) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlow hξ.le)) (Real.exp_pos _).le two_pos.le
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hFP hn)
    _ = δ := ENNReal.add_halves δ

end Cnf12

/-- **Lemma 12.8** (`lem:confine`), confinement. -/
theorem confinement (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R A : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => limsup (fun t : ℝ≥0 => P (S.confineEvent ξ t R A ε m)ᶜ) atTop) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.2 fun δ hδ => ?_
  obtain ⟨m₀, h⟩ := Cnf12.confinement_bound hd hξ hq S R A hε hδ
  exact ⟨m₀, fun m hm => limsup_le_of_le isCobounded_le_of_bot (h m hm)⟩

end NonposCharge.Proofs
