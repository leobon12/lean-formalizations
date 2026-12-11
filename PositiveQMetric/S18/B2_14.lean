import PositiveQMetric.S18.B2_Inputs
import PositiveQMetric.S18.B_23

/-!
# SV-18.14: menu cardinality and the common failure budget (second backward prover)

Blueprint `SV-18.14`, Proposition 13.31, (13.25), paper text lines 4396–4404
(PDF p. 83):

> There are `≤ Cδ^(−2K₀)` deterministic endpoint-menu pairs. All common
> geometric/unit/crossing failures are allocated once, outside a union bound
> over the endpoint events.

and SV-18.23 ("The common environment failure ζ was fixed once below, say,
`p_up/8` [...]; it is not multiplied by the endpoint-menu size").

The event-level transfer `CappedWitness ⊆ bad ∪ event` is the forward
prover's (`MenuTransfer.lean`, in progress at the meeting point). This file
discharges the two other SV-18.14 inputs of PR-SV-18-B:

* `s18b2_endpoint_menu_cardinality` — the pairs of SV-18.3 menus at accuracy
  `δ = ε^(B₀+1)`, each of size `≤ C_m δ^(−K₀)` for `δ < δ₀`, number at most
  `C_m² ε^(−2K₀(B₀+1))` for `ε < min(1, δ₀^(1/(B₀+1)))`:
  `S18EndpointMenuCardinalityInput`;
* `s18b2_common_environment_failure` — a finite family of common failure events
  with fixed budgets summing to `≤ p_up/8`, uniformly in the radius, gives
  `S18CommonEnvironmentFailureInput` for their union.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace PositiveQMetric

/-- SV-18.14, the endpoint-menu cardinality after `δ = ε^(B₀+1)`. -/
theorem s18b2_endpoint_menu_cardinality {G₁ G₂ : Type*} (V₁ : ℝ → Finset G₁)
    (V₂ : ℝ → Finset G₂) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀) (hB₀ : 0 ≤ B₀)
    (hV₁ : ∀ δ ∈ Ioo 0 δ₀, ((V₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hV₂ : ∀ δ ∈ Ioo 0 δ₀, ((V₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) :
    S18EndpointMenuCardinalityInput
      (fun ε => V₁ (ε ^ (B₀ + 1)) ×ˢ V₂ (ε ^ (B₀ + 1))) (Cm ^ 2) (2 * K₀ * (B₀ + 1))
      (min 1 (δ₀ ^ (1 / (B₀ + 1)))) := by
  intro ε hε
  obtain ⟨hε0, hεlt⟩ := hε
  have hB1 : 0 < B₀ + 1 := by linarith
  have hδpos : 0 < ε ^ (B₀ + 1) := Real.rpow_pos_of_pos hε0 _
  have hδlt : ε ^ (B₀ + 1) < δ₀ := by
    have h1 : ε < δ₀ ^ (1 / (B₀ + 1)) := lt_of_lt_of_le hεlt (min_le_right _ _)
    calc ε ^ (B₀ + 1) < (δ₀ ^ (1 / (B₀ + 1))) ^ (B₀ + 1) :=
          Real.rpow_lt_rpow hε0.le h1 hB1
      _ = δ₀ := by
          rw [← Real.rpow_mul hδ₀.le, one_div, inv_mul_cancel₀ hB1.ne', Real.rpow_one]
  have hδ : ε ^ (B₀ + 1) ∈ Ioo 0 δ₀ := ⟨hδpos, hδlt⟩
  have h1 := hV₁ _ hδ
  have h2 := hV₂ _ hδ
  have hpow0 : 0 ≤ (ε ^ (B₀ + 1)) ^ (-K₀) := Real.rpow_nonneg hδpos.le _
  rw [Finset.card_product, Nat.cast_mul]
  calc ((V₁ (ε ^ (B₀ + 1))).card : ℝ) * (V₂ (ε ^ (B₀ + 1))).card
      ≤ (Cm * (ε ^ (B₀ + 1)) ^ (-K₀)) * (Cm * (ε ^ (B₀ + 1)) ^ (-K₀)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg hCm hpow0)
    _ = Cm ^ 2 * ((ε ^ (B₀ + 1)) ^ (-K₀) * (ε ^ (B₀ + 1)) ^ (-K₀)) := by ring
    _ = Cm ^ 2 * (ε ^ (B₀ + 1)) ^ (-2 * K₀) := by
        rw [← Real.rpow_add hδpos]
        congr 2
        ring
    _ = Cm ^ 2 * ε ^ (-(2 * K₀ * (B₀ + 1))) := by
        rw [s18_endpoint_menu_power hε0.le B₀ K₀]

/-- SV-18.14/SV-18.23, the common environment: a finite family of failure events
`bad_i ε R` (geometric, unit, crossing, menu-access failures), each with a fixed
budget `ζ_i` uniform in the radius and `Σ ζ_i ≤ p_up/8`, has union of probability
`≤ p_up/8`. The budget is fixed once, before any menu or bin enumeration. -/
theorem s18b2_common_environment_failure {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Finset κ) (bad : κ → ℝ → ℝ → Set Ω)
    (ζ : κ → ℝ) {pUp εMax : ℝ}
    (hbad : ∀ i ∈ F, ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → P.real (bad i ε R) ≤ ζ i)
    (hsum : ∑ i ∈ F, ζ i ≤ pUp / 8) :
    S18CommonEnvironmentFailureInput P (fun ε R => ⋃ i ∈ F, bad i ε R) pUp εMax := by
  intro ε hε R hR
  calc P.real (⋃ i ∈ F, bad i ε R) ≤ ∑ i ∈ F, P.real (bad i ε R) :=
        measureReal_biUnion_finset_le F _
    _ ≤ ∑ i ∈ F, ζ i := Finset.sum_le_sum fun i hi => hbad i hi ε hε R hR
    _ ≤ pUp / 8 := hsum

end PositiveQMetric

#print axioms PositiveQMetric.s18b2_endpoint_menu_cardinality
#print axioms PositiveQMetric.s18b2_common_environment_failure
