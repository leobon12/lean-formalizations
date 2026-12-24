import ChargeContinuity.D9Fin

/-!
# `StD9`, part 7: the three events together

`trials`: the success event `A`, the data of all trials (`all_good`) and the pins (`pin_tail`) give the assertion of `StD9` with probability `≥ 1 - p'`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D9
variable {d : ℕ} [NeZero d]

theorem trials {K : NoiseKernel d} (hd : 2 ≤ d) {D : ℝ → Distr d → LSCMetric (Space d)} {χ : ℝ → ℝ} {w : Space d → ℝ} {Pw : ℝ} {η φ : PinDensity (Space d)} {δ a b C p' y N s t v B F E M Λ Lq R : ℝ} {k J : ℕ}
    (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 ≤ N) (hM : 0 ≤ M) (hE : 0 ≤ E) (hv : 0 < v) (hC : 0 < C) (hp : 0 < p') (hΛ : ∀ t ∈ Icc a b, |χ t| ≤ Λ) (hL : 0 ≤ Lq) (hlip : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |chg χ t - chg χ s| ≤ Lq * |t - s|)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hχ : |χ s - χ t| ≤ E * |s - t|) (hF : Big B (1 / v) F N k) (hst : |s - t| * F ≤ 1) (hB : 10 ≤ B) (hB1 : 2 * Lq / δ ≤ B) (hB2 : E + M ≤ B) (hB3 : Λ + b * M ≤ B) (hB4 : Λ / a + 1 + M ≤ B)
    (𝒪 : Finset (Space d ≃ₗᵢ[ℝ] Space d)) {Ω₀ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀) (h : ∀ O ∈ 𝒪, ∀ u ∈ Icc a b, Off P₀ (C * Real.exp (-y)) fun ω => Good D χ w Pw (rotP O φ) δ u N (nf S₀ (.pin η) ω))
    (hy : y = 8 * C * (𝒪.card * J + 1) / p' + 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : Nm d) (o : Fin J → Space d) (ho : ∀ l, o l ∈ Metric.closedBall (0 : Space d) R)
    {A : (Space d ≃ₗᵢ[ℝ] Space d) → Ω → Prop} (hA : Off P (p' / 4) fun ω => ∀ O ∈ 𝒪, A O ω) (hm : Off P (p' / 4) fun ω => ∀ O ∈ 𝒪, ∀ x ∈ Metric.closedBall (0 : Space d) R, |pinM η (rotF O (nf S ν ω)) x (msh k)| ≤ M * (k + 1)) :
    Off P p' fun ω => ∀ O ∈ 𝒪, A O ω ∧ ∀ l, (∀ u ∈ ({s, t} : Set ℝ), TrialEv D χ w Pw η φ (nf S ν ω) O (o l) (msh k) u s t (δ / 2) F) ∧
      |Real.log (unitS η χ s (rotF O (nf S ν ω)) (o l) (msh k) / unitS η χ t (rotF O (nf S ν ω)) (o l) (msh k))| ≤ v / 10 := by
  have h4 : 0 ≤ p' / 4 := by positivity
  have ev := all_good hd hC hp 𝒪 S₀ h hy hs ht S ν o k
  refine (((hA.and ev h4 h4).and hm (add_nonneg h4 h4) h4).le (by linarith)).mono fun ω hω O hO => ⟨hω.1.1 O hO, fun l => ⟨fun u hu => ?_, ?_⟩⟩
  · exact trial_concl ha hδ hδ1 hN hM hΛ hL hlip hs ht hu hF hst hB1 hB3 hB4 (hω.2 O hO _ (ho l)) (hω.1.2 O hO l u hu)
  · exact ratio_of hv hB hE hM hB2 hF hst hχ (hω.2 O hO _ (ho l))

end ChargeContinuity.D9
