import ChargeContinuity.B4Elig

/-!
# `StB5`, part 2: the routes of `StB4` with a second, smaller radius for the existence of a representative

`B4.Routed` has one radius `A` for "a main site near every point" and for "any main sites near two points are joined". `StB5` needs the first with `dℓ` and the second with a slightly larger `A`, for the SAME main sites. Both follow from the same bounds for the bad clusters.
-/

set_option autoImplicit false
open MeasureTheory Relation HigherDimLFPP.Perc StrongConfluence
open PositiveQMetric (Space NoiseKernel)
open NonposCharge (Setup)
open scoped ENNReal

namespace ChargeContinuity.B5
open B4

variable {d : ℕ}

/-- a main site within `dℓ(k+1)²2^{-k}` of every point -/
def Near (ℓ : ℝ) (G : Set (Zd d)) (k : ℕ) : Prop := ∀ x : Space d, ∃ v ∈ G, dist (pt ℓ k v) x ≤ d * ℓ * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k

theorem near_of_clusterBound (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) {E : Set (Zd d)} {M k : ℕ} (cE : Lat.ClusterBound (ext E M) (k ^ 2)) : Near ℓ (mainSites E M) k := fun x => by
  obtain ⟨v, hv, h⟩ := exists_main hd (h := 2⁻¹ ^ k) (by positivity) cE x
  refine ⟨v, hv, (dist_le_of_coord (by positivity) h).trans ?_⟩
  have h1 : ((k ^ 2 : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc (d : ℝ) * (ℓ * 2⁻¹ ^ k * (((k ^ 2 : ℕ) : ℝ) + 1)) ≤ d * (ℓ * 2⁻¹ ^ k * ((k : ℝ) + 1) ^ 2) := by gcongr
    _ = _ := by ring

/-- **`StB4` with the second radius** -/
theorem routes2 (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Zd d) {A B : ℝ} (hA : d * ℓ ≤ A) (hB : 0 ≤ B) (n : ℕ) : ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {O E : ℕ → Ω → Set (Zd d)}, (∀ k ω, E k ω ⊆ O k ω) →
      (∀ k ω, ∀ z ∈ E k ω, child a z ∈ O (k + 1) ω ∧ ∀ w, LAdj (child a z) w → w ∈ O (k + 1) ω) →
      (∀ k, ProductBound P (fun z => {ω | z ∉ O k ω}) r) → (∀ k, ProductBound P (fun z => {ω | z ∉ E k ω}) r) → (∀ k z, P {ω | z ∉ E k ω} ≤ thr d r) →
      ∀ k : ℕ, P {ω | ¬ (Near ℓ (mainSites (E k ω) (side ℓ a A B n k)) k ∧ Routed ℓ a (fun j => O j ω) (fun j => E j ω) (fun j => mainSites (E j ω) (side ℓ a A B n j)) (reg d B n k) A Λ k)} ≤
        ENNReal.ofReal (C * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  obtain ⟨C, Λ, hC, hΛ, h⟩ := routes hd hℓ a hA hB n
  have hR := rad_nonneg hℓ (siz_nonneg a) hA0.le
  set Q := (2 * (B + Rad ℓ (siz a) A) / ℓ + 3) ^ d with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨C + Q, Λ, by positivity, hΛ, ?_⟩
  intro Ω _ P _ r O E hEO hch iO iE hp k
  obtain ⟨N, -, hN, hN'⟩ := h hEO hch iO iE hp k
  set M := side ℓ a A B n
  have h1 : P {ω | ¬ Lat.ClusterBound (ext (E k ω) (M k)) (k ^ 2)} ≤ ENNReal.ofReal (Q * Real.exp (d * (n + 3) * k) * Real.exp (-(((k ^ 2 : ℕ) : ℝ) + 1))) :=
    (clusterBound_tail (iE k) (hp k) (boxF 0 (M k)) (k ^ 2)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_box_le hℓ a hA0.le hB n k) (Real.exp_pos _).le))
  refine (measure_mono (t := {ω | ¬ Lat.ClusterBound (ext (E k ω) (M k)) (k ^ 2)} ∪ N) fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 hN).trans ?_))
  · by_contra h2
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at h2
    exact hω ⟨near_of_clusterBound hd hℓ h2.1, hN' ω h2.2⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Q * Real.exp (d * (n + 3) * k) * Real.exp (-(((k ^ 2 : ℕ) : ℝ) + 1)) ≤ Q * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by push_cast; linarith)) hQ0
    linarith

/-- the same for labelings by the noise -/
theorem routes2_noise (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Zd d) {A B : ℝ} (hA : d * ℓ ≤ A) (hB : 0 ≤ B) (n : ℕ) : ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
    ∀ [NeZero d] {K : NoiseKernel d} {c C₀ : ℝ}, 0 < c → 0 ≤ C₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : Setup K P) {O Q : ℕ → Ω → Set (Zd d)},
      (∀ k z, IsNoiseEvent S (near ℓ c C₀ k z) {ω | z ∉ O k ω}) → (∀ k z, IsNoiseEvent S (near ℓ c C₀ k z) {ω | z ∉ Q k ω}) →
      (∀ k z, P {ω | z ∉ O k ω} ≤ thrN d ℓ a c C₀) → (∀ k z, P {ω | z ∉ Q k ω} ≤ thrN d ℓ a c C₀) →
      ∀ k : ℕ, P {ω | ¬ (Near ℓ (mainSites (eligible a (fun j => O j ω) (fun j => Q j ω) k) (side ℓ a A B n k)) k ∧
          Routed ℓ a (fun j => O j ω) (eligible a (fun j => O j ω) (fun j => Q j ω)) (fun j => mainSites (eligible a (fun j => O j ω) (fun j => Q j ω) j) (side ℓ a A B n j)) (reg d B n k) A Λ k)} ≤
        ENNReal.ofReal (C * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2)) := by
  obtain ⟨C, Λ, hC, hΛ, h⟩ := routes2 hd hℓ a hA hB n
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro _ K c C₀ hc hC₀ Ω _ P _ S O Q mO mQ hO hQ
  exact h (r := rng d ℓ a c C₀) (O := O) (E := fun k ω => eligible a (fun j => O j ω) (fun j => Q j ω) k) (fun k ω => eligible_subset _ _ _ k) (fun k ω z hz => eligible_child hz)
    (fun k => (productBound_labels S hℓ hc hC₀ (a := a) mO mQ k).1) (fun k => (productBound_labels S hℓ hc hC₀ mO mQ k).2) fun k z => (prob_eligible hO hQ k z).trans ENNReal.mul_div_le

end ChargeContinuity.B5
