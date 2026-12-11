import PositiveQMetric.S09.CoreEnergy
import PositiveQMetric.S09.PenaltyEnergy
import PositiveQMetric.S09.PenaltyIncrement

/-!
# The three energy sums of (9.15) (SV-09.12, SV-09.16–SV-09.18 assembled)

Blueprint steps SV-09.12 and SV-09.16–SV-09.18, composed into the three summed
squared coarse averages consumed by SV-09.20; paper (9.5), (9.12), (9.13),
PDF pp. 35–36, text lines 1862–1933.

* `core_energy_sum_le` (SV-09.16 + SV-09.17): for every frozen fine sample the
  core ratio is averaged over the coarse field **before** any spatial maximum
  (SV-09.14 Gaussian truncation at each deterministic center, SV-09.15
  oscillation moment), the summed bound is integrated separately, and a fixed
  high moment of the exterior product `F_S = Y_S Z_S` controls the fine maximum.
* `arm_energy_sum_le` (SV-09.18): coarse Jensen and `Σθ_S ≤ Θ`.
* `penalty_energy_sum_le` (SV-09.12): the entropy-square bound of SV-09.11 with
  the common coefficient maximum of SV-09.10, coarse Jensen and the factor `λ²`.

Each result has exactly the shape of one term of (9.15). No independence
between blocks, between coarse and fine noise in the selected graphs, or between
selected sections and fields is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- **SV-09.16 + SV-09.17.** The core term of (9.15). -/
theorem core_energy_sum_le {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (hs : s.Nonempty)
    (u : ι → H × Ω → ℝ) (G : H → ℝ) (X : ι → H → ℝ) (F : ι → Ω → ℝ) (K q : ℕ)
    (hq : 1 ≤ q) {a ξ C H₀ R N g E L k : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hR : 0 ≤ R) (hk : 0 ≤ k) (hN : 0 ≤ N)
    (hqrate : g / (q : ℝ) ≤ gaussianTruncationRate a ξ / 4)
    (hG : Measurable G)
    (hX : ∀ S ∈ s, HasLaw (X S) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) μH)
    (hG1 : Integrable (fun h => Real.exp (C * G h)) μH)
    (hosc1 : (∫ h, Real.exp (C * G h) ∂μH) ≤ H₀ * Real.exp (H₀ * Real.sqrt K))
    (hG2 : Integrable (fun h => Real.exp (2 * C * G h)) μH)
    (hosc2 : (∫ h, Real.exp (2 * C * G h) ∂μH) ≤ H₀ * Real.exp (H₀ * Real.sqrt K))
    (hum : ∀ S ∈ s, Measurable (u S)) (hu0 : ∀ S q, 0 ≤ u S q)
    (hFm : ∀ S ∈ s, Measurable (F S)) (hF0 : ∀ ω S, S ∈ s → 0 ≤ F S ω)
    (hFq : ∀ S ∈ s, Integrable (fun ω => F S ω ^ (2 * q)) P)
    (hcard : (s.card : ℝ) ≤ N * Real.exp (g * K))
    (hmoment : ∀ S ∈ s, (∫ ω, F S ω ^ (2 * q) ∂P) ≤ Real.exp (E * L))
    (hbound : ∀ S ∈ s, ∀ h ω, u S (h, ω) ≤ (k * R * F S ω) *
      (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-a * (K : ℝ)) * Real.exp (ξ * X S h))))
    (hsum : ∀ h ω, ∑ S ∈ s, u S (h, ω) ≤
      k * R * (s.sup' hs fun T => F T ω) * Real.exp (C * G h)) :
    (∀ S ∈ s, Integrable (fun ω => (∫ h, u S (h, ω) ∂μH) ^ 2) P) ∧
      (∑ S ∈ s, ∫ ω, (∫ h, u S (h, ω) ∂μH) ^ 2 ∂P) ≤
        (k * (Real.sqrt H₀ * Real.sqrt 2 + H₀) * R) ^ 2 * N ^ ((q : ℝ)⁻¹) *
          Real.exp ((E * (q : ℝ)⁻¹) * L - (gaussianTruncationRate a ξ / 4) * K +
            (H₀ / 2 + H₀) * Real.sqrt K) := by
  set b := gaussianTruncationRate a ξ with hbdef
  have hb : 0 < b := gaussianTruncationRate_pos ha hξ
  set c₀ := Real.sqrt H₀ * Real.sqrt 2 + H₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set z : ι → Ω → ℝ := fun S ω => ∫ h, u S (h, ω) ∂μH with hz
  have hM0 : ∀ ω, 0 ≤ s.sup' hs (fun T => F T ω) := by
    intro ω
    obtain ⟨S, hS⟩ := hs
    exact (hF0 ω S hS).trans (Finset.le_sup' (fun T => F T ω) hS)
  have hzmax : ∀ ω S, S ∈ s → z S ω ≤
      (k * c₀ * R) * (s.sup' hs (fun T => F T ω)) *
        Real.exp (-b * K / 2 + (H₀ / 2) * Real.sqrt K) := by
    intro ω S hS
    have h := averaged_core_ratio_max_le μH s hs (fun S h => u S (h, ω)) X G
      (fun S => F S ω) K (A := k * R) (M := s.sup' hs (fun T => F T ω)) ha hξ
      (mul_nonneg hk hR) hH₀ (fun T hT => hF0 ω T hT)
      (fun T hT => Finset.le_sup' (fun T => F T ω) hT) hG.aestronglyMeasurable hX hG2 hosc2
      (fun T hT => ((hum T hT).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun T _ => ae_of_all _ fun h => hu0 T (h, ω))
      (fun T hT => ae_of_all _ fun h => by
        have := hbound T hT h ω
        simpa [mul_assoc] using this)
    have hle : z S ω ≤ s.sup' hs (fun T => ∫ h, u T (h, ω) ∂μH) :=
      Finset.le_sup' (fun T => ∫ h, u T (h, ω) ∂μH) hS
    refine hle.trans (h.2.trans ?_)
    have hsq : Real.sqrt H₀ * Real.sqrt 2 ≤ c₀ := by rw [hc₀]; linarith
    have hexp : Real.exp (-b * K / 2 + H₀ * Real.sqrt K / 2) =
        Real.exp (-b * K / 2 + (H₀ / 2) * Real.sqrt K) := by congr 1; ring
    rw [hexp]
    have hpos : 0 ≤ k * R * (s.sup' hs (fun T => F T ω)) *
        Real.exp (-b * K / 2 + (H₀ / 2) * Real.sqrt K) := by
      have := hM0 ω; positivity
    calc k * R * (s.sup' hs fun T => F T ω) * Real.sqrt H₀ * Real.sqrt 2 *
          Real.exp (-b * K / 2 + (H₀ / 2) * Real.sqrt K)
        = (Real.sqrt H₀ * Real.sqrt 2) * (k * R * (s.sup' hs (fun T => F T ω)) *
            Real.exp (-b * K / 2 + (H₀ / 2) * Real.sqrt K)) := by ring
      _ ≤ c₀ * (k * R * (s.sup' hs (fun T => F T ω)) *
            Real.exp (-b * K / 2 + (H₀ / 2) * Real.sqrt K)) :=
          mul_le_mul_of_nonneg_right hsq hpos
      _ = _ := by ring
  have hzsum : ∀ ω, (∑ S ∈ s, z S ω) ≤
      (k * c₀ * R) * (s.sup' hs (fun T => F T ω)) * Real.exp (H₀ * Real.sqrt K) := by
    intro ω
    have h := averaged_core_ratio_sum_le μH s (fun S h => u S (h, ω)) G
      (C := C) (A := k * R) (M := s.sup' hs (fun T => F T ω)) (H := H₀) K hG1 hosc1
      (fun T hT => ((hum T hT).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun h T _ => hu0 T (h, ω)) (fun h => hsum h ω)
      (mul_nonneg (mul_nonneg hk hR) (hM0 ω))
    refine h.2.trans ?_
    have hH : H₀ ≤ c₀ := by
      rw [hc₀]; have := mul_nonneg (Real.sqrt_nonneg H₀) (Real.sqrt_nonneg 2); linarith
    have hpos : 0 ≤ k * R * (s.sup' hs (fun T => F T ω)) * Real.exp (H₀ * Real.sqrt K) := by
      have := hM0 ω; positivity
    calc k * R * (s.sup' hs fun T => F T ω) * H₀ * Real.exp (H₀ * Real.sqrt K)
        = H₀ * (k * R * (s.sup' hs (fun T => F T ω)) * Real.exp (H₀ * Real.sqrt K)) := by ring
      _ ≤ c₀ * (k * R * (s.sup' hs (fun T => F T ω)) * Real.exp (H₀ * Real.sqrt K)) :=
          mul_le_mul_of_nonneg_right hH hpos
      _ = _ := by ring
  have hzm : ∀ S ∈ s, AEStronglyMeasurable (z S) P := fun S hS =>
    ((hum S hS).stronglyMeasurable.integral_prod_left' (μ := μH)).aestronglyMeasurable
  have hz0 : ∀ ω S, S ∈ s → 0 ≤ z S ω := fun ω S _ =>
    integral_nonneg fun h => hu0 S (h, ω)
  have hqb : g / (q : ℝ) ≤ b / 4 := hqrate
  obtain ⟨_, hint, hbd⟩ := sum_averaged_core_ratio_sq_le P s hs F z q K hq
    (R := k * c₀ * R) (Cmax := H₀ / 2) (Csum := H₀) hN (by positivity) hb hqb hFm hF0 hFq
    hcard hmoment hzm hz0 hzmax hzsum
  refine ⟨hint, hbd.trans_eq ?_⟩
  ring_nf

/-- **SV-09.18.** The relative-arm term of (9.15). -/
theorem arm_energy_sum_le {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (θ : ι → H × Ω → ℝ) (G : H → ℝ) (K : ℕ) {R Θ C c L D : ℝ}
    (hc : 0 < c) (hΘ : 0 ≤ Θ) (hG : Measurable G) (hθ : ∀ S ∈ s, Measurable (θ S))
    (hθ0 : ∀ q S, S ∈ s → 0 ≤ θ S q) (hθsum : ∀ q, ∑ S ∈ s, θ S q ≤ Θ)
    (hG2 : Integrable (fun h => Real.exp (2 * C * G h)) μH)
    (hosc : (∫ h, Real.exp (2 * C * G h) ∂μH) ≤ D * Real.exp (D * Real.sqrt K)) :
    (∀ S ∈ s, Integrable (fun ω => (∫ h, (R * (2 : ℝ) ^ (-c * L)) *
        Real.exp (C * G h) * θ S (h, ω) ∂μH) ^ 2) P) ∧
      (∑ S ∈ s, ∫ ω, (∫ h, (R * (2 : ℝ) ^ (-c * L)) *
        Real.exp (C * G h) * θ S (h, ω) ∂μH) ^ 2 ∂P) ≤
        (Θ ^ 2 * D) * (R ^ 2 * Real.exp (-(2 * c * Real.log 2) * L + D * Real.sqrt K)) := by
  obtain ⟨_, h1, h2⟩ := sum_averaged_arm_ratio_sq_le_exp μH P s θ G K (R := R) (L := L)
    hc hΘ hG hθ hθ0 hθsum hG2 hosc
  refine ⟨h1, h2.trans_eq ?_⟩
  ring

/-- **SV-09.12 with coarse Jensen.** The penalty term of (9.15): for the
coarse-averaged `λ (d₀ + d₁)`, the summed squares are at most
`λ² · 64 C² B δ A²`, where `B` bounds the summed affected fractions,
`δ` the individual ones, and `A²` the second moment of the common coefficient. -/
theorem penalty_energy_sum_le {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (x Pc d : Fin 2 → ι → H × Ω → ℝ) (M : H × Ω → ℝ)
    {lam δ B C A : ℝ} (hδ : 0 < δ) (hB0 : 0 ≤ B) (hA : 1 ≤ A)
    (hM2 : Integrable (fun q => M q ^ 2) (μH.prod P))
    (hmoment : (∫ q, M q ^ 2 ∂(μH.prod P)) ≤ A ^ 2)
    (hdm : ∀ i S, S ∈ s → Measurable (d i S))
    (hx : ∀ q i S, S ∈ s → 0 ≤ x i S q)
    (hxδ : ∀ q i S, S ∈ s → x i S q ≤ δ)
    (hBsum : ∀ q i, ∑ S ∈ s, x i S q ≤ B)
    (hP : ∀ q i S, S ∈ s → 1 ≤ Pc i S q)
    (hM : ∀ q i S, S ∈ s → Pc i S q ≤ M q)
    (hd : ∀ q i S, S ∈ s → 0 ≤ d i S q)
    (hzero : ∀ q i S, S ∈ s → x i S q = 0 → d i S q = 0)
    (hbound : ∀ q i S, S ∈ s → 0 < x i S q →
      d i S q ≤ C * x i S q * (Pc i S q + Real.log (δ / x i S q))) :
    (∀ S ∈ s, Integrable (fun ω => (∫ h, lam * (d 0 S (h, ω) + d 1 S (h, ω)) ∂μH) ^ 2) P) ∧
      (∑ S ∈ s, ∫ ω, (∫ h, lam * (d 0 S (h, ω) + d 1 S (h, ω)) ∂μH) ^ 2 ∂P) ≤
        lam ^ 2 * (64 * C ^ 2 * B * δ * A ^ 2) := by
  obtain ⟨hint, hsum⟩ := sum_integral_two_mark_subset_entropy_le_of_second_moment
    (μH.prod P) s x Pc d M hδ hB0 hA hM2 hmoment
    (fun i S hS => (hdm i S hS).aestronglyMeasurable) hx hxδ hBsum hP hM hd hzero hbound
  have hc : ∀ S ∈ s, Measurable (fun q => lam * (d 0 S q + d 1 S q)) := fun S hS =>
    ((hdm 0 S hS).add (hdm 1 S hS)).const_mul lam
  have hcL : ∀ S ∈ s, MemLp (fun q => lam * (d 0 S q + d 1 S q)) 2 (μH.prod P) := by
    intro S hS
    apply (memLp_two_iff_integrable_sq (hc S hS).aestronglyMeasurable).mpr
    have : (fun q => (lam * (d 0 S q + d 1 S q)) ^ 2) =
        fun q => lam ^ 2 * (d 0 S q + d 1 S q) ^ 2 := by funext q; ring
    rw [this]
    exact (hint S hS).const_mul _
  have hJ : ∀ S ∈ s, _ := fun S hS => memLp_coarseAverage_and_mean μH P (hc S hS) (hcL S hS)
  refine ⟨fun S hS => (hJ S hS).1.integrable_sq, ?_⟩
  calc (∑ S ∈ s, ∫ ω, (∫ h, lam * (d 0 S (h, ω) + d 1 S (h, ω)) ∂μH) ^ 2 ∂P)
      ≤ ∑ S ∈ s, ∫ q, (lam * (d 0 S q + d 1 S q)) ^ 2 ∂(μH.prod P) :=
        Finset.sum_le_sum fun S hS => (hJ S hS).2.2
    _ = lam ^ 2 * ∑ S ∈ s, ∫ q, (d 0 S q + d 1 S q) ^ 2 ∂(μH.prod P) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [← integral_const_mul]
        congr 1
        funext q
        ring
    _ ≤ lam ^ 2 * (64 * C ^ 2 * B * δ * A ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg lam)

end PositiveQMetric

#print axioms PositiveQMetric.core_energy_sum_le
#print axioms PositiveQMetric.arm_energy_sum_le
#print axioms PositiveQMetric.penalty_energy_sum_le
