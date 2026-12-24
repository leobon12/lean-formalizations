import ChargeContinuity.SkelS1
import ChargeContinuity.SkelSScal
import ChargeContinuity.SkelCB
import ChargeContinuity.SkelD2

/-!
# Derivations between the steps of Section 8, part 4: the calibrated units, from `StB7`, `StC11`, the units of `StA4`, `StD7`, `StS1`, `StS2`

`stCal`: order of the constants, checked by Lean: `K` → `p₀`, `p₁` (the smallest of those of `StC11`, `StD7`(c), `StS1`, `StS2`, and `1/2`) → `χ`, `[a,b]`, `Λ = |χ(a)| + √(2d)(b-a)` → `b₀` (the largest of `StD7`(c), `StS1`, `StS2`) → the data `w, P, p, η` of (4.8) → `β` (`StB7`(b)) → the units of Section 2 → `R̄` (`StC11`) → the factors `κ_t` of `StD7`(c) → `StS1`, `StS2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

variable {d : ℕ}

theorem scalF_eq {c : ℝ → ℝ} (hc : ∀ t, 0 < c t) (D : ℝ → Distr d → LSCMetric (Space d)) : scalF c D = fun t g => ST.smul (c t) (hc t) (D t g) := funext fun t => funext fun _ => scal_eq (hc t) _

theorem scalF_scalF {a b : ℝ → ℝ} (ha : ∀ t, 0 < a t) (hb : ∀ t, 0 < b t) (D : ℝ → Distr d → LSCMetric (Space d)) : scalF a (scalF b D) = scalF (fun t => a t * b t) D :=
  funext fun t => funext fun _ => scal_scal (ha t) (hb t) _

variable [NeZero d]

/-- the class of Definition 1.1 is closed under deterministic factors -/
theorem isFam_scalF {K : NoiseKernel d} (hA : NdA4 d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {c : ℝ → ℝ} (hc : ∀ t, 0 < c t) : IsFam K χ (scalF c D) := by
  rw [scalF_eq hc]; exact fun t ht => (hA K).1 t (χ t) (D t) (hD t ht) (c t) (hc t)

theorem isCal_mono {b₀ b₁ : ℝ} (h : b₀ ≤ b₁) {w : Space d → ℝ} {Pw p : ℝ} {η : PinDensity (Space d)} (hw : IsCal b₁ w Pw p η) : IsCal b₀ w Pw p η := { hw with lower := by linarith [hw.lower] }

theorem stCal (hd : 2 ≤ d) (hB7 : NdB7 d) (hA : NdA4 d) (h11 : StC11 d) (h7w : StD7w d) (h7c : StD7c d) (h1 : StS1 d) (h2 : StS2 d) : StCal d := by
  intro K χ D hD a b ha hab
  obtain ⟨pc, hpc, H11⟩ := h11 hd K
  obtain ⟨q₀, q₁, hq₀, hq₁, H7⟩ := h7c K
  obtain ⟨r₀, r₁, hr₀, hr₁, H1⟩ := h1 K
  obtain ⟨s₀, s₁, hs₀, hs₁, H2⟩ := h2 K
  -- the allowances
  obtain ⟨p₀, hp₀, l1, l2, l3, l4, l5⟩ : ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ pc ∧ p₀ ≤ q₀ ∧ p₀ ≤ r₀ ∧ p₀ ≤ s₀ ∧ p₀ < 1 :=
    ⟨min (min pc q₀) (min (min r₀ s₀) (1 / 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)⟩
  obtain ⟨p₁, hp₁, m1, m2, m3, m4⟩ : ∃ p₁ : ℝ, 0 < p₁ ∧ p₁ ≤ pc ∧ p₁ ≤ q₁ ∧ p₁ ≤ r₁ ∧ p₁ ≤ s₁ :=
    ⟨min (min pc q₁) (min r₁ s₁), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the bound for `χ` on `I`, the exponent of the calibration
  obtain ⟨hLip, hβ⟩ := hB7 K χ D hD
  obtain ⟨β, hβ0, hβ1, c, hc, hcβ⟩ := hβ a b ha hab.le
  set Λ : ℝ := |χ a| + √(2 * d) * (b - a)
  have hΛ : ∀ t ∈ Icc a b, |χ t| ≤ Λ := fun t ht => by
    have h3 := hLip a t ha (ha.trans_le ht.1)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
    have h4 : √(2 * (d : ℝ)) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
    linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]
  obtain ⟨e₇, he₇, H7'⟩ := H7 a b Λ
  obtain ⟨e₁, H1'⟩ := H1 χ a b
  obtain ⟨e₂, H2'⟩ := H2 χ a b
  obtain ⟨w, Pw, p, η, hw⟩ := h7w (max e₇ (max e₁ e₂)) (he₇.trans_le (le_max_left _ _))
  -- the units of Section 2, `StC11`
  obtain ⟨κ₁, hκ₁, hF1, hU1⟩ := (hA K).2 χ D hD p₀ hp₀ l5
  rw [← scalF_eq hκ₁] at hF1 hU1
  have hU2 : IsUnit2 K (scalF κ₁ D) (Icc a b) p₀ := ⟨fun t ht => hU1.low t (ha.trans_le ht.1), fun t ht => hU1.upp t (ha.trans_le ht.1)⟩
  obtain ⟨Rb, hRb, hup⟩ := H11 χ (scalF κ₁ D) a b β p₀ p₁ ha hab.le hp₀ l1 hp₁ m1 hF1 hU2 hβ0 hβ1 ⟨c, hc, hcβ⟩
  have hW : IsWork K χ (scalF κ₁ D) a b β 1 Rb p₀ p₁ :=
    ⟨ha, hab.le, hF1, hβ0.le, hβ1, ⟨c, hc, hcβ⟩, fun t ht => ⟨countable_singleton t, singleton_subset_iff.2 ht, one_pos, le_rfl, hRb, hU2.low t ht, hup t ht⟩⟩
  -- the calibration
  obtain ⟨κ, C, -, hκ, -, hW', hcal⟩ := H7' w Pw p η (isCal_mono (le_max_left _ _) hw) χ (scalF κ₁ D) β 1 Rb p₀ p₁ l2 m2 hW hΛ
  refine ⟨fun t => κ t * κ₁ t, fun t => mul_pos (hκ t) (hκ₁ t), ?_⟩
  rw [← scalF_scalF hκ hκ₁]
  exact ⟨H1' _ β _ _ (hW'.mono l3 m3) w Pw p η (isCal_mono ((le_max_left _ _).trans (le_max_right _ _)) hw) hcal, H2' _ β _ _ (hW'.mono l4 m4) w Pw p η (isCal_mono ((le_max_right _ _).trans (le_max_right _ _)) hw) hcal⟩

end ChargeContinuity.SkelS
