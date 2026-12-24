import AlmostSureLFPP.ExqCouple
import AlmostSureLFPP.ExqPerc
import NonposCharge.Proofs.S15Ker

/-!
# The exponent in the plane, part 8: the tails of the shell crossing of the mollified field

`plane_tails`: for every `η > 0` and small `ε`, the crossing of the shell `C_b \ C_a` for `h ∗ ϱ_ε` is below `ε^{1-ψq+η}` or above `ε^{1-ψq-η}` with probability less than `1/2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (normLGFLaw)
open LQGMetric.DDDF (crossLenIn phiMN)
open LQGMetric.Blueprint (closedUnitSquare)
open SupercriticalLQGUniqueness
open scoped ENNReal

namespace AlmostSureLFPP.Exq

/-- The crossing cost of the shell for `h ∗ ϱ_ε`, in every dimension. -/
def cross {d : ℕ} (ψ : ℝ) (ϱ : Mollifier d) (a b : ℝ) (ε : Scale) (h : Distribution d) : ℝ≥0∞ := crossT (fun p => weightedDistanceIn ψ (mollify ϱ ε h) univ p.1 p.2) a b

theorem measurable_cross {d : ℕ} (ψ : ℝ) (ϱ : Mollifier d) (a b : ℝ) (ε : Scale) : Measurable (cross ψ ϱ a b ε) := by
  let F : Distribution d → C(Space d, ℝ) := fun h => ⟨mollify ϱ ε h, continuous_mollify ϱ ε h⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun x => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ϱ ε x)
  have h := (Proofs.S15Ker.measurable_setDist_plDist ψ (cbox (0 : Space d) a) (lsph 0 b)).comp hF
  have e : cross ψ ϱ a b ε = (fun f : C(Space d, ℝ) => setDist (fun p => plDist ψ f p.1 p.2) (cbox 0 a) (lsph 0 b)) ∘ F := by
    funext g
    simp only [Function.comp, cross, crossT, plDist_eq ψ (F g).continuous]
    rfl
  rw [e]
  exact h

/-- The probability that the crossing for the rescaled field is in a set. -/
theorem prob_cross_resc {r : ℝ} (hr : 0 < r) (z : Space 2) (ψ : ℝ) (ϱ : Mollifier 2) (a b : ℝ) (ε : Scale) {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    normLGFLaw 2 (cross ψ ϱ a b ε ⁻¹' S) = normLGFLaw 2 {h | cross ψ ϱ a b ε (resc r z h) ∈ S} := by
  conv_lhs => rw [← map_resc hr z]
  exact Measure.map_apply (measurable_resc r z) (measurable_cross ψ ϱ a b ε hS)

/-- The tails along dyadic scales, with an error `e^{ψ (C √n + C)}`. -/
theorem dyadic_tails {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) (ϱ : Mollifier 2) {a b : ℝ} (ha : 0 < a) (hab : a < b) {s : ℝ} (hs : 0 < s) (hsb : s * (2 * b) ≤ 1 / 2) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : Scale, (2 : ℝ)⁻¹ ^ n / 2 ≤ s * ε.1 → s * ε.1 ≤ (2 : ℝ)⁻¹ ^ n →
      normLGFLaw 2 (cross ψ ϱ a b ε ⁻¹' Iio (ENNReal.ofReal ((s * Real.exp (ψ * (C * √n + C)))⁻¹ * (2 : ℝ) ^ (-(1 - ψ * q + η) * n)))) ≤ ENNReal.ofReal (2 * ζ) ∧
      normLGFLaw 2 (cross ψ ϱ a b ε ⁻¹' Ioi (ENNReal.ofReal (s⁻¹ * Real.exp (ψ * (C * √n + C)) * (2 : ℝ) ^ (-(1 - ψ * q - η) * n)))) ≤ ENNReal.ofReal (2 * ζ) := by
  have hψ0 : 0 ≤ ψ := (mem_Ioi.1 hψ).le
  obtain ⟨C, hC, H⟩ := coupled ϱ hs hζ
  refine ⟨C, hC, ?_⟩
  refine (H.and (noise_cross hψ hq ha hab ctr hs hη hζ)).mono fun n hn ε h1 h2 => ?_
  obtain ⟨Ω', m', Q, W, φ, R, hQ, hW, hφ, hR, hf, hsn, hB⟩ := hn.1 ε h1 h2
  have hN := hn.2 Q W hW
  have hφm := measurable_noise hW hφ
  have hY := measurable_crossLenIn_window ψ ctr hs (2 * b) (aff ctr s '' cbox 0 a) (aff ctr s '' lsph 0 b)
  set Y : C(ℂ, ℝ) → ℝ≥0∞ := fun f => crossLenIn ψ (fun x => f x) (aff ctr s '' obox 0 (2 * b)) (aff ctr s '' cbox 0 a) (aff ctr s '' lsph 0 b) with hYdef
  have hsnd : ∀ S : Set ℝ≥0∞, MeasurableSet S → R (Prod.snd ⁻¹' (Y ⁻¹' S)) = Q {ω | crossLenIn ψ (fun z => phiMN W Q 0 n z ω) (aff ctr s '' obox 0 (2 * b)) (aff ctr s '' cbox 0 a) (aff ctr s '' lsph 0 b) ∈ S} := fun S hS => by
    rw [← Measure.map_apply measurable_snd (hY hS), hsn, Measure.map_apply hφm (hY hS)]
    simp only [← hφ]
    rfl
  have hfst : ∀ S : Set ℝ≥0∞, MeasurableSet S → normLGFLaw 2 (cross ψ ϱ a b ε ⁻¹' S) = R {p | cross ψ ϱ a b ε (resc s (iso ctr) p.1) ∈ S} := fun S hS => by
    rw [prob_cross_resc hs (iso ctr) ψ ϱ a b ε hS, ← hf, Measure.map_apply measurable_fst]
    · rfl
    · exact ((measurable_cross ψ ϱ a b ε).comp (measurable_resc s _)) hS
  set m := C * √n + C
  let Bad : Set (Distribution 2 × C(ℂ, ℝ)) := {p | ∃ x : Space 2, aff ctr s x ∈ closedUnitSquare ∧ m < |mollify ϱ ε (resc s (iso ctr) p.1) x - p.2 (aff ctr s x)|}
  have hgood : ∀ p ∉ Bad, ∀ x : Space 2, aff ctr s x ∈ aff ctr s '' obox (0 : Space 2) (2 * b) → |mollify ϱ ε (resc s (iso ctr) p.1) x - p.2 (aff ctr s x)| ≤ m := fun p hp x hx => by
    obtain ⟨y, hy, e⟩ := hx
    exact not_lt.1 fun hl => hp ⟨x, e ▸ aff_mem_square hs hsb hy, hl⟩
  have hb : 0 < b := ha.trans hab
  have hse : 0 < s * Real.exp (ψ * m) := by positivity
  have hfin : ENNReal.ofReal ζ + ENNReal.ofReal ζ = ENNReal.ofReal (2 * ζ) := by rw [← ENNReal.ofReal_add hζ.le hζ.le]; congr 1; ring
  constructor
  · rw [hfst _ measurableSet_Iio, ← hfin]
    refine (measure_mono (t := Bad ∪ Prod.snd ⁻¹' (Y ⁻¹' Iio (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - ψ * q + η) * n))))) ?_).trans ((measure_union_le _ _).trans (add_le_add hB ((hsnd _ measurableSet_Iio).le.trans hN.1)))
    intro p hp
    by_contra hno
    simp only [mem_union, not_or] at hno
    refine hno.2 ?_
    have hle := crossLenIn_le_crossT (ξ := ψ) (φ := fun z => p.2 z) (c := ctr) (U := aff ctr s '' obox 0 (2 * b)) hψ0 (continuous_mollify ϱ ε (resc s (iso ctr) p.1)) hs hab (m := m)
      (image_mono (cbox_subset_obox (by linarith))) (fun x hx => by rw [abs_sub_comm]; exact hgood p hno.1 x (mem_image_of_mem _ (cbox_subset_obox (by linarith) hx)))
    refine lt_of_le_of_lt hle ?_
    have hp' : cross ψ ϱ a b ε (resc s (iso ctr) p.1) < ENNReal.ofReal ((s * Real.exp (ψ * m))⁻¹ * (2 : ℝ) ^ (-(1 - ψ * q + η) * n)) := hp
    have h3 := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hse).ne' ENNReal.ofReal_ne_top hp'
    rwa [← ENNReal.ofReal_mul hse.le, mul_inv_cancel_left₀ hse.ne'] at h3
  · rw [hfst _ measurableSet_Ioi, ← hfin]
    refine (measure_mono (t := Bad ∪ Prod.snd ⁻¹' (Y ⁻¹' Ioi (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - ψ * q - η) * n))))) ?_).trans ((measure_union_le _ _).trans (add_le_add hB ((hsnd _ measurableSet_Ioi).le.trans hN.2)))
    intro p hp
    by_contra hno
    simp only [mem_union, not_or] at hno
    refine hno.2 ?_
    have hle := crossT_le_crossLenIn (ξ := ψ) (g := mollify ϱ ε (resc s (iso ctr) p.1)) (φ := fun z => p.2 z) (c := ctr) (U := aff ctr s '' obox 0 (2 * b)) (a := a) (b := b) hψ0 hs (m := m) (hgood p hno.1)
    have hp' : ENNReal.ofReal (s⁻¹ * Real.exp (ψ * m) * (2 : ℝ) ^ (-(1 - ψ * q - η) * n)) < cross ψ ϱ a b ε (resc s (iso ctr) p.1) := hp
    have h3 := hp'.trans_le hle
    rw [ENNReal.ofReal_mul (by positivity)] at h3
    exact lt_of_mul_lt_mul_left' h3

end AlmostSureLFPP.Exq
