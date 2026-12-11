import PositiveQMetric.Field.AnnularBlock
import PositiveQMetric.S01.BadCount

/-!
# The full nonnegative annular Gaussian Hölder inequality and the bad-event count

SV-01.15–SV-01.16; Lemma 2.3, display (2.6) and the sentence after it, paper text
lines 285–349 (PDF pp. 6–7).

F-0's `annular_gaussian_block_dyadic` proves (2.6) for real nonnegative variables
measurable for the (uncompleted) restriction-modulo-constants sigma fields
`restrictionSigma h U = fieldSigma0 h U`. Here we extend it, with the same constants, to
variables with values in `[0,∞]` that are measurable for the completed sigma fields (that
is, almost surely equal to a measurable function of the restriction), including infinite
values and infinite moments, by truncation and monotone convergence. The count bound is
the subset-union argument of `badCount_le_of_intersection_bounds`, with its intersection
premise discharged by the extended inequality applied to indicators.

The geometry: `U i` is any set inside the open annulus around `z i` with radii
`a 2^{-m_i} < b 2^{-m_i}`; a compact template `z_i + r_i T` with `a' ≤ ‖u‖ ≤ b'` on `T`
and fixed buffers is the special case `a < a'`, `b' < b`. The scales are an integer
sequence with gaps at least `L`; a finite sequence is the first `n` terms of such a
sequence (extend it by steps of `L`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace PositiveQMetric.S01

theorem iSup_mul_iSup_of_monotone {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ k, f k) * (⨆ k, g k) = ⨆ k, f k * g k := by
  rw [ENNReal.iSup_mul]
  simp_rw [ENNReal.mul_iSup]
  apply le_antisymm
  · exact iSup_le fun i => iSup_le fun j =>
      le_iSup_of_le (max i j) (mul_le_mul' (hf (le_max_left _ _)) (hg (le_max_right _ _)))
  · exact iSup_le fun k => le_iSup_of_le k (le_iSup_of_le k le_rfl)

/-- A finite product commutes with increasing suprema in `[0,∞]`. -/
theorem finsetProd_iSup_of_monotone {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i, Monotone (f i)) :
    ∏ i ∈ s, (⨆ k, f i k) = ⨆ k, ∏ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hmono : Monotone fun k => ∏ i ∈ s, f i k := fun k l hkl =>
      Finset.prod_le_prod' fun i _ => hf i hkl
    rw [Finset.prod_insert hj, ih, iSup_mul_iSup_of_monotone (hf j) hmono]
    simp_rw [Finset.prod_insert hj]

theorem iSup_min_natCast_add_one (a : ℝ≥0∞) : ⨆ k : ℕ, min a ((k : ℝ≥0∞) + 1) = a := by
  have htop : ⨆ k : ℕ, ((k : ℝ≥0∞) + 1) = ⊤ :=
    top_le_iff.1 (ENNReal.iSup_natCast ▸ iSup_mono fun k => le_self_add)
  rw [← inf_iSup_eq, htop]
  exact inf_top_eq a

theorem monotone_min_natCast_add_one (a : ℝ≥0∞) :
    Monotone fun k : ℕ => min a ((k : ℝ≥0∞) + 1) := fun k l hkl =>
  min_le_min le_rfl (by gcongr)

/-- Truncation and monotone convergence: a block inequality for real nonnegative
measurable variables gives the same inequality for `[0,∞]`-valued measurable variables. -/
theorem blockBound_ennreal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (m : Fin n → MeasurableSpace Ω) (hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω))
    {p : ℝ} (hp : 0 < p)
    (hreal : ∀ F : Fin n → Ω → ℝ, (∀ i, Measurable[m i] (F i)) → (∀ i ω, 0 ≤ F i ω) →
      ∫⁻ ω, ENNReal.ofReal (∏ i, F i ω) ∂P ≤
        ∏ i, (∫⁻ ω, ENNReal.ofReal (F i ω) ^ p ∂P) ^ p⁻¹)
    (G : Fin n → Ω → ℝ≥0∞) (hG : ∀ i, Measurable[m i] (G i)) :
    ∫⁻ ω, ∏ i, G i ω ∂P ≤ ∏ i, (∫⁻ ω, G i ω ^ p ∂P) ^ p⁻¹ := by
  let T : ℕ → Fin n → Ω → ℝ≥0∞ := fun k i ω => min (G i ω) ((k : ℝ≥0∞) + 1)
  have hTne : ∀ k i ω, T k i ω ≠ ⊤ := fun k i ω =>
    ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hTm : ∀ k i, Measurable[m i] (T k i) := fun k i => (hG i).min measurable_const
  have hstep : ∀ k, ∫⁻ ω, ∏ i, T k i ω ∂P ≤ ∏ i, (∫⁻ ω, G i ω ^ p ∂P) ^ p⁻¹ := by
    intro k
    have h := hreal (fun i ω => (T k i ω).toReal) (fun i => (hTm k i).ennreal_toReal)
      (fun i ω => ENNReal.toReal_nonneg)
    have hofReal : ∀ i ω, ENNReal.ofReal (T k i ω).toReal = T k i ω := fun i ω =>
      ENNReal.ofReal_toReal (hTne k i ω)
    have hprod : ∀ ω, ENNReal.ofReal (∏ i, (T k i ω).toReal) = ∏ i, T k i ω := by
      intro ω
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      exact Finset.prod_congr rfl fun i _ => hofReal i ω
    simp only [hprod, hofReal] at h
    refine h.trans (Finset.prod_le_prod' fun i _ => ?_)
    refine ENNReal.rpow_le_rpow (lintegral_mono fun ω => ?_) (inv_nonneg.2 hp.le)
    exact ENNReal.rpow_le_rpow (min_le_left _ _) hp.le
  have hmeas : ∀ k, Measurable fun ω => ∏ i, T k i ω := fun k =>
    Finset.measurable_prod _ fun i _ => ((hTm k i).mono (hm i) le_rfl)
  have hmono : Monotone fun k ω => ∏ i, T k i ω := fun k l hkl ω =>
    Finset.prod_le_prod' fun i _ => monotone_min_natCast_add_one (G i ω) hkl
  have hlim : ∀ ω, ∏ i, G i ω = ⨆ k, ∏ i, T k i ω := by
    intro ω
    rw [← finsetProd_iSup_of_monotone _ (fun i k => T k i ω)
      (fun i => monotone_min_natCast_add_one (G i ω))]
    exact Finset.prod_congr rfl fun i _ => (iSup_min_natCast_add_one (G i ω)).symm
  simp_rw [hlim]
  rw [lintegral_iSup hmeas hmono]
  exact iSup_le hstep

/-- SV-01.15: Lemma 2.3, display (2.6), for all `[0,∞]`-valued variables measurable for the
completed annular restriction-modulo-constants sigma fields, including infinite values and
moments. The constants `κ, L` are chosen before the probability space, the field and the
geometry; the same constants serve SV-01.16. -/
theorem sv01_15_annular_holder {d : ℕ} (hd : 1 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (x : Rd d) (z : ℕ → Rd d) (m : ℕ → ℤ), (∀ i, m i + L ≤ m (i + 1)) →
      (∀ i, ‖z i - x‖ ≤ κ * (1 / 2 : ℝ) ^ m i) →
      ∀ (n : ℕ) (U : Fin n → Set (Rd d)) (F : Fin n → Ω → ℝ≥0∞),
      (∀ i, U i ⊆ ann (z i) (a * (1 / 2 : ℝ) ^ m i) (b * (1 / 2 : ℝ) ^ m i)) →
      (∀ i, ∃ G : Ω → ℝ≥0∞, Measurable[restrictionSigma h (U i)] G ∧ F i =ᵐ[P] G) →
      ∫⁻ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫⁻ ω, F i ω ^ p ∂P) ^ p⁻¹ := by
  obtain ⟨κ, hκ, L, hL⟩ := annular_gaussian_block_dyadic hd ha hab hp
  refine ⟨κ, hκ, L, ?_⟩
  intro Ω _ P _ h hh x z m hm hz n U F hU hF
  choose G hGm hFG using hF
  have hall : ∀ᵐ ω ∂P, ∀ i, F i ω = G i ω := ae_all_iff.2 hFG
  have hlhs : ∫⁻ ω, ∏ i, F i ω ∂P = ∫⁻ ω, ∏ i, G i ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hall] with ω hω
    exact Finset.prod_congr rfl fun i _ => hω i
  have hrhs : ∀ i, ∫⁻ ω, F i ω ^ p ∂P = ∫⁻ ω, G i ω ^ p ∂P := fun i =>
    lintegral_congr_ae ((hFG i).mono fun ω hω => by simp only [hω])
  rw [hlhs, Finset.prod_congr rfl fun i _ => by rw [hrhs i]]
  exact blockBound_ennreal P (fun i => restrictionSigma h (U i))
    (fun i => restrictionSigma_le_ambient hh.measurable (U i)) (by linarith)
    (fun F' hF'm hF'0 => hL P h hh x z m hm hz n U F' hU hF'm hF'0) G hGm

/-- (2.6) for real nonnegative variables, with ordinary expectations, when their `p`-th
moments are finite: the product is then integrable. -/
theorem sv01_15_real_form {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} {p : ℝ}
    (hp : 1 < p) (F : Fin n → Ω → ℝ) (hF0 : ∀ i ω, 0 ≤ F i ω)
    (hFm : ∀ i, AEMeasurable (F i) P)
    (hmom : ∀ i, Integrable (fun ω => F i ω ^ p) P)
    (hineq : ∫⁻ ω, ∏ i, ENNReal.ofReal (F i ω) ∂P ≤
      ∏ i, (∫⁻ ω, ENNReal.ofReal (F i ω) ^ p ∂P) ^ p⁻¹) :
    Integrable (fun ω => ∏ i, F i ω) P ∧
      ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ p ∂P) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ i ω, ENNReal.ofReal (F i ω) ^ p = ENNReal.ofReal (F i ω ^ p) := fun i ω =>
    ENNReal.ofReal_rpow_of_nonneg (hF0 i ω) hp0.le
  have hmomE : ∀ i, ∫⁻ ω, ENNReal.ofReal (F i ω) ^ p ∂P =
      ENNReal.ofReal (∫ ω, F i ω ^ p ∂P) := by
    intro i
    simp_rw [hpow]
    rw [ofReal_integral_eq_lintegral_ofReal (hmom i)
      (ae_of_all _ fun ω => Real.rpow_nonneg (hF0 i ω) p)]
  have hprodE : ∀ ω, ∏ i, ENNReal.ofReal (F i ω) = ENNReal.ofReal (∏ i, F i ω) := fun ω =>
    (ENNReal.ofReal_prod_of_nonneg fun i _ => hF0 i ω).symm
  simp_rw [hprodE, hmomE] at hineq
  have hfin : ∫⁻ ω, ENNReal.ofReal (∏ i, F i ω) ∂P < ⊤ :=
    hineq.trans_lt (ENNReal.prod_lt_top fun i _ =>
      ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hp0.le) ENNReal.ofReal_ne_top)
  have hprodm : AEMeasurable (fun ω => ∏ i, F i ω) P :=
    Finset.aemeasurable_fun_prod _ fun i _ => hFm i
  have hint : Integrable (fun ω => ∏ i, F i ω) P := by
    refine ⟨hprodm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => Finset.prod_nonneg fun i _ => hF0 i ω)]
    exact hfin
  refine ⟨hint, ?_⟩
  have hnonneg : ∀ i, 0 ≤ ∫ ω, F i ω ^ p ∂P := fun i =>
    integral_nonneg fun ω => Real.rpow_nonneg (hF0 i ω) p
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω => Finset.prod_nonneg fun i _ => hF0 i ω)] at hineq
  have hrpow : ∀ i, ENNReal.ofReal (∫ ω, F i ω ^ p ∂P) ^ p⁻¹ =
      ENNReal.ofReal ((∫ ω, F i ω ^ p ∂P) ^ p⁻¹) := fun i =>
    ENNReal.ofReal_rpow_of_nonneg (hnonneg i) (inv_nonneg.2 hp0.le)
  simp_rw [hrpow] at hineq
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (hnonneg i) _] at hineq
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (hnonneg i) _)).1 hineq

open scoped Classical in
/-- SV-01.16: the unnumbered consequence of (2.6). With the constants of SV-01.15, if the
events `B i` lie in the completed annular sigma fields and `P (B i) ≤ q ≤ 1`, then at least
`δ n` of them occur with probability at most `2^n q^{δ n / p}`. The value `q = 0` and
arbitrary real `δ` are included. -/
theorem sv01_16_bad_count {d : ℕ} (hd : 1 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (x : Rd d) (z : ℕ → Rd d) (m : ℕ → ℤ), (∀ i, m i + L ≤ m (i + 1)) →
      (∀ i, ‖z i - x‖ ≤ κ * (1 / 2 : ℝ) ^ m i) →
      ∀ (n : ℕ) (U : Fin n → Set (Rd d)) (B : Fin n → Set Ω),
      (∀ i, U i ⊆ ann (z i) (a * (1 / 2 : ℝ) ^ m i) (b * (1 / 2 : ℝ) ^ m i)) →
      (∀ i, ∃ E : Set Ω, MeasurableSet[restrictionSigma h (U i)] E ∧ B i =ᵐ[P] E) →
      ∀ (δ : ℝ) (q : ℝ≥0∞), q ≤ 1 → (∀ i, P (B i) ≤ q) →
        P {ω | δ * n ≤ ((Finset.univ.filter (fun i => ω ∈ B i)).card : ℝ)} ≤
          (2 : ℝ≥0∞) ^ n * q ^ (δ * n / p) := by
  classical
  obtain ⟨κ, hκ, L, hL⟩ := sv01_15_annular_holder hd ha hab hp
  refine ⟨κ, hκ, L, ?_⟩
  intro Ω _ P _ h hh x z m hm hz n U B hU hB δ q hq hBq
  have hp0 : 0 < p := by linarith
  choose E hEm hBE using hB
  apply badCount_le_of_intersection_bounds P n B hp0 q hq
  intro S
  -- indicators of the events in `S`, and the constant one elsewhere
  let F : Fin n → Ω → ℝ≥0∞ := fun i => if i ∈ S then (E i).indicator 1 else 1
  have hFm : ∀ i, Measurable[restrictionSigma h (U i)] (F i) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [F, if_pos hi]
      exact Measurable.indicator measurable_const (hEm i)
    · simp only [F, if_neg hi]
      exact measurable_const
  have hineq := hL P h hh x z m hm hz n U F hU (fun i => ⟨F i, hFm i, ae_eq_refl _⟩)
  have hEamb : ∀ i, MeasurableSet (E i) := fun i =>
    restrictionSigma_le_ambient hh.measurable (U i) _ (hEm i)
  have hprod : ∀ ω, ∏ i, F i ω = (⋂ i ∈ S, E i).indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ ⋂ i ∈ S, E i
    · rw [indicator_of_mem hω]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [F, if_pos hi, indicator_of_mem ((mem_iInter₂.1 hω) i hi), Pi.one_apply]
      · simp only [F, if_neg hi, Pi.one_apply]
    · rw [indicator_of_notMem hω]
      simp only [mem_iInter₂, not_forall] at hω
      obtain ⟨i, hi, hiE⟩ := hω
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [F, if_pos hi, indicator_of_notMem hiE]
  have hint : P (⋂ i ∈ S, B i) = P (⋂ i ∈ S, E i) := by
    apply measure_congr
    have hall : ∀ᵐ ω ∂P, ∀ i, (ω ∈ B i ↔ ω ∈ E i) := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [hBE i] with ω hω
      exact Iff.of_eq (congrArg (fun s : Prop => s) hω)
    filter_upwards [hall] with ω hω
    simp only [mem_iInter₂, eq_iff_iff]
    exact ⟨fun hx i hi => (hω i).1 (hx i hi), fun hx i hi => (hω i).2 (hx i hi)⟩
  have hlhs : ∫⁻ ω, ∏ i, F i ω ∂P = P (⋂ i ∈ S, E i) := by
    simp_rw [hprod]
    exact lintegral_indicator_one (MeasurableSet.biInter S.countable_toSet fun i _ => hEamb i)
  have hmom : ∀ i, (∫⁻ ω, F i ω ^ p ∂P) ^ p⁻¹ ≤ if i ∈ S then q ^ p⁻¹ else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [F, if_pos hi]
      have hpow : ∀ ω, ((E i).indicator (1 : Ω → ℝ≥0∞) ω) ^ p = (E i).indicator 1 ω := by
        intro ω
        by_cases hω : ω ∈ E i
        · simp [indicator_of_mem hω]
        · simp [indicator_of_notMem hω, ENNReal.zero_rpow_of_pos hp0]
      simp_rw [hpow]
      rw [lintegral_indicator_one (hEamb i), ← measure_congr (hBE i)]
      exact ENNReal.rpow_le_rpow (hBq i) (inv_nonneg.2 hp0.le)
    · simp [F, if_neg hi]
  rw [hint, ← hlhs]
  refine hineq.trans ((Finset.prod_le_prod' fun i _ => hmom i).trans (le_of_eq ?_))
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  congr 1
  field_simp

#print axioms finsetProd_iSup_of_monotone
#print axioms blockBound_ennreal
#print axioms sv01_15_annular_holder
#print axioms sv01_15_real_form
#print axioms sv01_16_bad_count

end PositiveQMetric.S01
