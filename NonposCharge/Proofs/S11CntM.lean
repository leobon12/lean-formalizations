import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

/-!
# Proposition 11.17 (`prop:count`), part D1: the counting argument of Step 6 for abstract events
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace NonposCharge.Proofs.Cnt

variable {ι : Type*} [DecidableEq ι]

/-- Every `k`-set of `G` contains one of the sets with the property `p`. -/
theorem count_low {G : Finset ι} {n k : ℕ} (hn : G.card = n) {p : Finset ι → Prop} [DecidablePred p] (h : ∀ Z ⊆ G, Z.card = k → ∃ Z' ⊆ Z, p Z') :
    n.choose k ≤ ∑ Z' ∈ G.powerset.filter (fun Z' => Z'.card ≤ k ∧ p Z'), n ^ (k - Z'.card) := by
  choose! φ h1 h2 using h
  rw [← hn, ← Finset.card_powersetCard]
  have hmaps : ∀ Z ∈ Finset.powersetCard k G, φ Z ∈ G.powerset.filter (fun Z' => Z'.card ≤ k ∧ p Z') := fun Z hZ => by
    obtain ⟨e1, e2⟩ := Finset.mem_powersetCard.1 hZ
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((h1 Z e1 e2).trans e1), (Finset.card_le_card (h1 Z e1 e2)).trans e2.le, h2 Z e1 e2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun Z' hZ' => ?_
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.powersetCard (k - Z'.card) G) (fun Z => Z \ Z') (fun Z hZ => ?_) fun Z₁ hZ₁ Z₂ hZ₂ h12 => ?_) ?_
  · obtain ⟨e1, e2⟩ := Finset.mem_filter.1 hZ
    obtain ⟨e3, e4⟩ := Finset.mem_powersetCard.1 e1
    have e5 : Z' ⊆ Z := e2 ▸ h1 Z e3 e4
    exact Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset.trans e3, by rw [Finset.card_sdiff_of_subset e5, e4]⟩
  · have key : ∀ Z, Z ∈ (Finset.powersetCard k G).filter (fun Z => φ Z = Z') → Z' ⊆ Z := fun Z hZ => by
      obtain ⟨e1, e2⟩ := Finset.mem_filter.1 hZ
      obtain ⟨e3, e4⟩ := Finset.mem_powersetCard.1 e1
      exact e2 ▸ h1 Z e3 e4
    dsimp only at h12
    rw [← Finset.sdiff_union_of_subset (key Z₁ hZ₁), h12, Finset.sdiff_union_of_subset (key Z₂ hZ₂)]
  · rw [Finset.card_powersetCard]
    exact Nat.choose_le_pow _ _

/-- The number of the sets `Z' ⊂ Vis` with at least `a` elements in `Act`, with weights. -/
theorem count_up {Vis Act : Finset ι} {k a N₃ : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (hV : (Vis.card : ℝ) ≤ Q) (hA : Act.card ≤ N₃) {𝒮 : Finset (Finset ι)}
    (h𝒮 : ∀ Z ∈ 𝒮, Z.card ≤ k ∧ Z ⊆ Vis ∧ a ≤ (Z ∩ Act).card) : ∑ Z ∈ 𝒮, Q ^ (k - Z.card) ≤ 2 ^ N₃ * ((k + 1) * Q ^ (k - a)) := by
  have hQ0 : 0 ≤ Q := by linarith
  let f : ℕ → ℝ := fun s => if s ≤ k - a then Q ^ (k - a - s) else 0
  have hf0 : ∀ s, 0 ≤ f s := fun s => by simp only [f]; split_ifs <;> positivity
  have hinj : Set.InjOn (fun Z : Finset ι => (Z ∩ Act, Z \ Act)) 𝒮 := fun Z₁ _ Z₂ _ h => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    dsimp only at e1 e2
    rw [← Finset.sdiff_union_inter Z₁ Act, ← Finset.sdiff_union_inter Z₂ Act, e1, e2]
  calc ∑ Z ∈ 𝒮, Q ^ (k - Z.card) ≤ ∑ Z ∈ 𝒮, f (Z \ Act).card := Finset.sum_le_sum fun Z hZ => by
        obtain ⟨e1, e2, e3⟩ := h𝒮 Z hZ
        have e4 : (Z \ Act).card + (Z ∩ Act).card = Z.card := Finset.card_sdiff_add_card_inter Z Act
        simp only [f]
        rw [ite_eq_left (by omega)]
        exact pow_le_pow_right₀ hQ (by omega)
    _ = ∑ q ∈ 𝒮.image (fun Z => (Z ∩ Act, Z \ Act)), f q.2.card := (Finset.sum_image (f := fun q : Finset ι × Finset ι => f q.2.card) hinj).symm
    _ ≤ ∑ q ∈ Act.powerset ×ˢ Vis.powerset, f q.2.card := Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
        obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.1 hq
        exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right, Finset.mem_powerset.2 (Finset.sdiff_subset.trans (h𝒮 Z hZ).2.1)⟩) fun q _ _ => hf0 _
    _ = 2 ^ Act.card * ∑ m ∈ Finset.range (Vis.card + 1), (Vis.card.choose m : ℝ) * f m := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Finset.sum_powerset_apply_card (f := f)]
        push_cast
        simp only [nsmul_eq_mul]
    _ ≤ 2 ^ N₃ * ((k + 1) * Q ^ (k - a)) := by
        refine mul_le_mul (pow_le_pow_right₀ one_le_two hA) ?_ (Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hf0 _)) (by positivity)
        have h1 : ∀ m, (Vis.card.choose m : ℝ) * f m ≤ if m ≤ k - a then Q ^ (k - a) else 0 := fun m => by
          simp only [f]
          split_ifs with h
          · calc (Vis.card.choose m : ℝ) * Q ^ (k - a - m) ≤ Q ^ m * Q ^ (k - a - m) := by
                  refine mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Nat.choose_le_pow _ _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hV m)) (by positivity)
              _ = _ := by rw [← pow_add]; congr 1; omega
          · rw [mul_zero]
        refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 : ((Finset.range (Vis.card + 1)).filter fun m => m ≤ k - a) ⊆ Finset.range (k + 1) := fun m hm => by
          have := (Finset.mem_filter.1 hm).2
          exact Finset.mem_range.2 (by omega)
        have h3 := Finset.card_le_card h2
        rw [Finset.card_range] at h3
        exact_mod_cast h3

/-- The counting argument. -/
theorem count_core {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (𝒵 : Finset ι) {k a n N₃ : ℕ} {Q Λ : ℝ} (hQ : 1 ≤ Q) (hΛ : 0 ≤ Λ) (hnQ : (n : ℝ) ≤ Q)
    {T A : Finset ι → Set X} {F : Set X} (hT : ∀ Z ⊆ 𝒵, NullMeasurableSet (T Z) μ) (hA : ∀ Z ⊆ 𝒵, Z.card ≤ k → μ (A Z) ≤ ENNReal.ofReal Λ * μ (T Z))
    (hF : ∀ x ∈ F, ∃ G ⊆ 𝒵, n ≤ G.card ∧ ∀ Z ⊆ G, Z.card = k → ∃ Z' ⊆ Z, x ∈ A Z')
    (hc : ∀ x, ∃ Vis Act : Finset ι, (Vis.card : ℝ) ≤ Q ∧ Act.card ≤ N₃ ∧ ∀ Z ⊆ 𝒵, Z.card ≤ k → x ∈ T Z → Z ⊆ Vis ∧ a ≤ (Z ∩ Act).card) :
    (n.choose k : ℝ≥0∞) * μ F ≤ ENNReal.ofReal (Λ * (2 ^ N₃ * ((k + 1) * Q ^ (k - a)))) := by
  classical
  obtain ⟨𝒲, h𝒲'⟩ : ∃ 𝒲 : Finset (Finset ι), ∀ Z, Z ∈ 𝒲 ↔ Z ⊆ 𝒵 ∧ Z.card ≤ k := ⟨𝒵.powerset.filter fun Z => Z.card ≤ k, fun Z => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have h𝒲 : ∀ Z ∈ 𝒲, Z ⊆ 𝒵 ∧ Z.card ≤ k := fun Z => (h𝒲' Z).1
  let w : Finset ι → ℝ≥0∞ := fun Z => ENNReal.ofReal (Q ^ (k - Z.card))
  let ψ : X → ℝ≥0∞ := fun x => ∑ Z ∈ 𝒲, w Z * (toMeasurable μ (A Z)).indicator 1 x
  have hψm : Measurable ψ := Finset.measurable_sum _ fun Z _ => (measurable_one.indicator (measurableSet_toMeasurable _ _)).const_mul _
  have h1 : F ⊆ {x | (n.choose k : ℝ≥0∞) ≤ ψ x} := fun x hx => by
    obtain ⟨G, hG, hnG, hZ⟩ := hF x hx
    obtain ⟨G', hG', hn'⟩ := Finset.exists_subset_card_eq hnG
    have h2 := count_low hn' (p := fun Z => x ∈ A Z) fun Z hZ' => hZ Z (hZ'.trans hG')
    have h3 : (n.choose k : ℝ≥0∞) ≤ ∑ Z' ∈ G'.powerset.filter (fun Z' => Z'.card ≤ k ∧ x ∈ A Z'), (n : ℝ≥0∞) ^ (k - Z'.card) := by exact_mod_cast h2
    refine h3.trans ((Finset.sum_le_sum (g := fun Z => w Z * (toMeasurable μ (A Z)).indicator 1 x) fun Z hZ' => ?_).trans (Finset.sum_le_sum_of_subset fun Z hZ' => ?_))
    · have h4 : x ∈ toMeasurable μ (A Z) := subset_toMeasurable _ _ (Finset.mem_filter.1 hZ').2.2
      rw [indicator_of_mem h4, Pi.one_apply, mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hnQ _)
    · obtain ⟨e1, e2, -⟩ := Finset.mem_filter.1 hZ'
      exact (h𝒲' Z).2 ⟨(Finset.mem_powerset.1 e1).trans (hG'.trans hG), e2⟩
  have hTi : ∀ Z ∈ 𝒲, μ (T Z) = ∫⁻ x, (T Z).indicator 1 x ∂μ := fun Z hZ => (lintegral_indicator_one₀ (hT Z (h𝒲 Z hZ).1)).symm
  have hTm : ∀ Z ∈ 𝒲, AEMeasurable (fun x => (T Z).indicator (1 : X → ℝ≥0∞) x) μ := fun Z hZ => aemeasurable_one.indicator₀ (hT Z (h𝒲 Z hZ).1)
  calc (n.choose k : ℝ≥0∞) * μ F ≤ (n.choose k : ℝ≥0∞) * μ {x | (n.choose k : ℝ≥0∞) ≤ ψ x} := by gcongr
    _ ≤ ∫⁻ x, ψ x ∂μ := mul_meas_ge_le_lintegral hψm _
    _ = ∑ Z ∈ 𝒲, w Z * μ (A Z) := by
        rw [lintegral_finsetSum _ fun Z _ => (measurable_one.indicator (measurableSet_toMeasurable _ _)).const_mul _]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_toMeasurable _ _)), lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    _ ≤ ∑ Z ∈ 𝒲, ENNReal.ofReal Λ * (w Z * μ (T Z)) := Finset.sum_le_sum fun Z hZ => by
        calc w Z * μ (A Z) ≤ w Z * (ENNReal.ofReal Λ * μ (T Z)) := by gcongr; exact hA Z (h𝒲 Z hZ).1 (h𝒲 Z hZ).2
          _ = _ := by ring
    _ = ENNReal.ofReal Λ * ∫⁻ x, ∑ Z ∈ 𝒲, w Z * (T Z).indicator 1 x ∂μ := by
        rw [← Finset.mul_sum, lintegral_finsetSum' _ fun Z hZ => (hTm Z hZ).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun Z hZ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hTi Z hZ]
    _ ≤ ENNReal.ofReal Λ * ∫⁻ _x, ENNReal.ofReal (2 ^ N₃ * ((k + 1) * Q ^ (k - a))) ∂μ := by
        gcongr with x
        obtain ⟨Vis, Act, hV, hAc, h⟩ := hc x
        have h2 := count_up hQ hV hAc (k := k) (a := a) (𝒮 := 𝒲.filter fun Z => x ∈ T Z) fun Z hZ => by
          obtain ⟨e1, e2⟩ := Finset.mem_filter.1 hZ
          exact ⟨(h𝒲 Z e1).2, h Z (h𝒲 Z e1).1 (h𝒲 Z e1).2 e2⟩
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h2)
        rw [ENNReal.ofReal_sum_of_nonneg fun Z _ => by positivity, Finset.sum_filter]
        refine Finset.sum_congr rfl fun Z _ => ?_
        by_cases hx : x ∈ T Z
        · rw [indicator_of_mem hx, ite_eq_left hx, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hx, ite_eq_right hx, mul_zero]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul hΛ]

end NonposCharge.Proofs.Cnt
