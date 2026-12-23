import NonposCharge.Proofs.S09DenInd
import NonposCharge.Proofs.S09DenCon

/-!
# Lemma 9.10 (`lem:density`): density of good labels
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- The union bound in part (c): `G i` stands for `𝓑_i ∩ {‖g_i‖_* ≤ ε}`, `X i` for `{‖g_i‖_* > ε}`. -/
theorem count_union_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (I : Finset (Fin N)) (B X : Fin N → Set Ω) {p ϑ : ℝ} (hp : 0 ≤ p) (hϑ : 0 < ϑ)
    (hG : ∀ T ⊆ I, P (⋂ i ∈ T, B i ∩ (X i)ᶜ) ≤ ENNReal.ofReal (p ^ T.card)) :
    P {ω | 2 * ϑ * N ≤ Set.ncard {i : Fin N | i ∈ I ∧ ω ∈ B i}} ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * p ^ (ϑ * N)) + P {ω | ϑ * N ≤ Set.ncard {i : Fin N | ω ∈ X i}} := by
  classical
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
  rcases le_or_gt 1 p with h1 | h1
  · refine prob_le_one.trans (le_add_right ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le h2N (Real.one_le_rpow h1 (by positivity)))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine prob_le_one.trans (le_add_right ?_)
    simp
  have hN' : (0 : ℝ) < ϑ * N := mul_pos hϑ (by exact_mod_cast hN)
  set m := ⌈ϑ * N⌉₊ with hm
  have hsub : {ω | 2 * ϑ * N ≤ Set.ncard {i : Fin N | i ∈ I ∧ ω ∈ B i}} ⊆
      (⋃ T ∈ I.powersetCard m, ⋂ i ∈ T, B i ∩ (X i)ᶜ) ∪ {ω | ϑ * N ≤ Set.ncard {i : Fin N | ω ∈ X i}} := by
    intro ω hω
    by_contra hn
    rw [mem_union, not_or] at hn
    obtain ⟨hn1, hn2⟩ := hn
    have e1 : Set.ncard {i : Fin N | i ∈ I ∧ ω ∈ B i} = (I.filter fun i => ω ∈ B i).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
    have e2 : Set.ncard {i : Fin N | ω ∈ X i} = (Finset.univ.filter fun i => ω ∈ X i).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
    have h3 : 2 * ϑ * N ≤ ((I.filter fun i => ω ∈ B i).card : ℝ) := by rw [← e1]; exact hω
    have h4 : ((Finset.univ.filter fun i => ω ∈ X i).card : ℝ) < ϑ * N := by rw [← e2]; exact not_le.1 hn2
    have h5 : (I.filter fun i => ω ∈ B i).card ≤
        (I.filter fun i => ω ∈ B i ∧ ω ∉ X i).card + (Finset.univ.filter fun i => ω ∈ X i).card := by
      refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
      have hi' := Finset.mem_filter.1 hi
      by_cases hx : ω ∈ X i
      · exact Finset.mem_union_right _ (by simp [hx])
      · exact Finset.mem_union_left _ (by simp [hx, hi'.1, hi'.2])
    have h6 : m ≤ (I.filter fun i => ω ∈ B i ∧ ω ∉ X i).card := by
      refine Nat.ceil_le.2 ?_
      have : ((I.filter fun i => ω ∈ B i).card : ℝ) ≤
        (I.filter fun i => ω ∈ B i ∧ ω ∉ X i).card + (Finset.univ.filter fun i => ω ∈ X i).card := by exact_mod_cast h5
      linarith
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h6
    refine hn1 (mem_iUnion₂.2 ⟨T, Finset.mem_powersetCard.2 ⟨hT.trans (Finset.filter_subset _ _), hTc⟩, ?_⟩)
    exact mem_iInter₂.2 fun i hi => (Finset.mem_filter.1 (hT hi)).2
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  have hpm : p ^ m ≤ p ^ (ϑ * N) := by
    rw [← Real.rpow_natCast]
    rcases hp.eq_or_lt with h0 | h0
    · have hm0 : (m : ℝ) ≠ 0 := (hN'.trans_le (Nat.le_ceil _)).ne'
      rw [← h0, Real.zero_rpow hm0, Real.zero_rpow hN'.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le (Nat.le_ceil _)
  calc P (⋃ T ∈ I.powersetCard m, ⋂ i ∈ T, B i ∩ (X i)ᶜ)
      ≤ ∑ T ∈ I.powersetCard m, P (⋂ i ∈ T, B i ∩ (X i)ᶜ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ I.powersetCard m, ENNReal.ofReal (p ^ m) := Finset.sum_le_sum fun T hT => by
        have h := Finset.mem_powersetCard.1 hT
        rw [← h.2]; exact hG T h.1
    _ = ENNReal.ofReal ((I.powersetCard m).card * p ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ hpm (pow_nonneg hp _) (by positivity))
        have h7 : (I.powersetCard m).card ≤ 2 ^ N := by
          refine (Finset.card_le_card (fun T hT => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hT).1)).trans ?_
          rw [Finset.card_powerset]
          exact Nat.pow_le_pow_right two_pos ((Finset.card_le_univ I).trans_eq (Fintype.card_fin N))
        exact_mod_cast h7

/-- **Lemma 9.10** (`lem:density`). -/
theorem label_density (hd : 3 ≤ d) (K : NoiseKernel d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b₀ : ℕ, IsBaseShift K b₀ → ∀ L : ℕ, b₀ + 12 ≤ L → ∀ J₁ N : ℕ, L - b₀ ≤ J₁ →
      ∀ z : Fin N → Space d,
      (∀ i i' : Fin N, i < i' → z i' ∈ cbox (z i) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)))) →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (mY : Fin N → MeasurableSpace Ω),
      (∀ i, mY i ≤ mΩ) →
      iIndep (fun o : Option (Fin N) => o.elim
        (noiseBlockSigma P S.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)))
        fun i => noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔ mY i) P →
      ∀ ε : ℝ, 0 < ε → ∀ B Bε : Fin N → Set Ω,
      (∀ i : Fin N, DeterminedBy P (mY i ⊔
        (⨆ (l : ℝ) (_ : 0 ≤ l) (x ∈ (annA : Set (Space d))), MeasurableSpace.comap
          (S.H ((J₁ + i * L - (L - b₀) : ℕ) : ℝ) ((J₁ + i * L : ℕ) + l)
            (z i + (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) • x)) inferInstance) ⊔
        ⨆ x ∈ cbox (0 : Space d) 17, MeasurableSpace.comap
          (S.H ((J₁ + i * L - (L - b₀) : ℕ) : ℝ) ((J₁ + i * L : ℕ) : ℝ)
            (z i + (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) • x)) inferInstance) (Bε i)) →
      (∀ i, ∀ᵐ ω ∂P, ω ∈ B i → starNorm (S.coarseIncr (L - b₀) (z i) (J₁ + i * L) ω) ≤ ENNReal.ofReal ε → ω ∈ Bε i) →
      (∀ (I : Finset (Fin N)) (p : ℝ), 0 ≤ p → (∀ i ∈ I, P (Bε i) ≤ ENNReal.ofReal p) →
        P (⋂ i ∈ I, B i ∩ {ω | starNorm (S.coarseIncr (L - b₀) (z i) (J₁ + i * L) ω) ≤ ENNReal.ofReal ε}) ≤
          ENNReal.ofReal (p ^ I.card)) ∧
      ∀ ϑ ∈ Ioo (0 : ℝ) 1, C ≤ ε * ϑ * (2 : ℝ) ^ (L - b₀) →
        P {ω | ϑ * N ≤ Set.ncard {i : Fin N | ENNReal.ofReal ε <
            starNorm (S.coarseIncr (L - b₀) (z i) (J₁ + i * L) ω)}} ≤
          ENNReal.ofReal (2 * Real.exp (-c * ε ^ 2 * ϑ ^ 2 * (2 : ℝ) ^ (2 * (L - b₀)) * N)) ∧
        ∀ (I : Finset (Fin N)) (p : ℝ), 0 ≤ p → (∀ i ∈ I, P (Bε i) ≤ ENNReal.ofReal p) →
          P {ω | 2 * ϑ * N ≤ Set.ncard {i : Fin N | i ∈ I ∧ ω ∈ B i}} ≤
            ENNReal.ofReal ((2 : ℝ) ^ N * p ^ (ϑ * N) +
              2 * Real.exp (-c * ε ^ 2 * ϑ ^ 2 * (2 : ℝ) ^ (2 * (L - b₀)) * N)) := by
  obtain ⟨c, C, hc, hC, hcount⟩ := exists_count_tail K
  refine ⟨c, C, hc, hC, ?_⟩
  intro b₀ hb₀ L hL J₁ N hJ z hz Ω mΩ P S mY hmY hind ε hε B Bε hBε hincl
  have := S.isProbabilityMeasure
  have hprod := measure_biInter_label S hb₀ hL hJ z hz mY hmY hind Bε hBε
  have ha : ∀ (I : Finset (Fin N)) (p : ℝ), 0 ≤ p → (∀ i ∈ I, P (Bε i) ≤ ENNReal.ofReal p) →
      P (⋂ i ∈ I, B i ∩ {ω | starNorm (S.coarseIncr (L - b₀) (z i) (J₁ + i * L) ω) ≤ ENNReal.ofReal ε}) ≤
        ENNReal.ofReal (p ^ I.card) := by
    intro I p hp hI
    have hsub : ∀ᵐ ω ∂P, ω ∈ (⋂ i ∈ I, B i ∩
        {ω | starNorm (S.coarseIncr (L - b₀) (z i) (J₁ + i * L) ω) ≤ ENNReal.ofReal ε}) → ω ∈ ⋂ i ∈ I, Bε i := by
      filter_upwards [ae_all_iff.2 hincl] with ω hω h
      exact mem_iInter₂.2 fun i hi => hω i (mem_iInter₂.1 h i hi).1 (mem_iInter₂.1 h i hi).2
    refine (measure_mono_ae hsub).trans ?_
    rw [hprod I, ENNReal.ofReal_pow hp]
    exact Finset.prod_le_pow_card _ _ _ hI
  refine ⟨ha, fun ϑ hϑ hCε => ?_⟩
  have hb := hcount (L - b₀) L J₁ N (by omega) hJ z S ε hε ϑ hϑ hCε
  refine ⟨hb, fun I p hp hI => ?_⟩
  have h := count_union_bound (P := P) I B
    (fun i => {ω | ENNReal.ofReal ε < starNorm (S.coarseIncr (L - b₀) (z i) (J₁ + i * L) ω)}) hp hϑ.1 fun T hT => by
      simpa only [compl_ofPred, not_lt] using ha T p hp fun i hi => hI i (hT hi)
  refine h.trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add_right hb _

end NonposCharge.Proofs
