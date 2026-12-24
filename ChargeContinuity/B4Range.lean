import StrongConfluence.NoiPair
import HigherDimLFPP.Perc.Defs

/-!
# `StB4`, part 5: finite range from locality in the noise

* `productBound_of_disjoint`: events of the noise in the sets `V z`, disjoint for sites at distance `> r`, have finite range `r`.
* `productBound_noise`: the sites `i` of level `k` at `ℓ 2^{-k} i`, and events of the noise of scales `< 2^{-k}` near the balls with radius `C 2^{-k}` around them; the range `⌈(2C + 2c)/ℓ⌉` does not depend on `k`.

The `σ`-algebra `noiseBlockSigma` contains the null sets.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory PositiveQMetric StrongConfluence StrongConfluence.Noi HigherDimLFPP.Perc
open NonposCharge (Setup)

namespace ChargeContinuity.B4

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem productBound_of_disjoint (S : Setup K P) {r : ℤ} (V : Zd d → Set (ℝ × Space d)) (hV : ∀ x y, ¬ WithinInf r x y → Disjoint (V x) (V y)) {B : Zd d → Set Ω}
    (hB : ∀ z, MeasurableSet[noiseBlockSigma P S.W (V z)] (B z)) : ProductBound P B r := fun A hA => by
  have hi := (iIndep_noise S (fun i : A => V i) fun i j hij => hV i j (hA i i.2 j j.2 fun h => hij (Subtype.ext h))).meas_iInter (s := fun i : A => B i) fun i => hB i
  rw [show (⋂ x ∈ A, B x) = ⋂ i : A, B i from by ext; simp, hi]
  exact (Finset.prod_coe_sort A fun x => P (B x)).le

/-- **Finite range in lattice units.** -/
theorem productBound_noise (S : Setup K P) {ℓ c C : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (k : ℕ) {B : Zd d → Set Ω}
    (hB : ∀ z : Zd d, MeasurableSet[noiseBlockSigma P S.W (region c (Metric.closedBall (WithLp.toLp 2 fun i => ℓ * 2⁻¹ ^ k * (z i : ℝ) : Space d) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k))] (B z)) :
    ProductBound P B (⌈(2 * C + 2 * c) / ℓ⌉₊ : ℕ) := by
  refine productBound_of_disjoint S _ (fun x y hxy => ?_) hB
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  unfold WithinInf at hxy
  push Not at hxy
  obtain ⟨i, hi⟩ := hxy
  have h1 : (⌈(2 * C + 2 * c) / ℓ⌉₊ : ℝ) < |(x i : ℝ) - y i| := by exact_mod_cast hi
  have h2 : 2 * C + 2 * c < ℓ * |(x i : ℝ) - y i| := by
    have := (div_lt_iff₀' hℓ).1 ((Nat.le_ceil _).trans_lt h1); exact this
  refine disjoint_region hc fun u hu w hw => ?_
  rw [mem_closedBall_iff_norm] at hu hw
  set p : Space d := WithLp.toLp 2 fun i => ℓ * 2⁻¹ ^ k * (x i : ℝ) with hp
  set q : Space d := WithLp.toLp 2 fun i => ℓ * 2⁻¹ ^ k * (y i : ℝ) with hq
  have h3 : |(p - q) i| ≤ ‖p - q‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p - q) i
  have h4 : (p - q) i = 2⁻¹ ^ k * (ℓ * ((x i : ℝ) - y i)) := by change ℓ * 2⁻¹ ^ k * (x i : ℝ) - ℓ * 2⁻¹ ^ k * (y i : ℝ) = _; ring
  rw [h4, abs_mul, abs_of_pos hr, abs_mul, abs_of_pos hℓ] at h3
  have h5 := mul_lt_mul_of_pos_left h2 hr
  have h6 : ‖p - q‖ ≤ ‖u - p‖ + ‖u - w‖ + ‖w - q‖ := by
    calc ‖p - q‖ = ‖-(u - p) + (u - w) + (w - q)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans_eq (by rw [norm_neg])) _)
  nlinarith

omit [NeZero d] in
/-- the same for events which are only almost surely events of the noise -/
theorem productBound_congr {B B' : Zd d → Set Ω} {r : ℤ} (h : ProductBound P B r) (hBB : ∀ z, B' z =ᵐ[P] B z) : ProductBound P B' r := fun A hA => by
  have h1 : (⋂ x ∈ A, B' x : Set Ω) =ᵐ[P] ⋂ x ∈ A, B x := by
    have h2 : ∀ᵐ ω ∂P, ∀ z ∈ A, (ω ∈ B' z ↔ ω ∈ B z) := (Finset.eventually_all A).2 fun z _ => (hBB z).mono fun ω h => iff_of_eq h
    filter_upwards [h2] with ω h3
    exact propext (by simp only [Set.mem_iInter]; exact forall₂_congr h3)
  rw [measure_congr h1, Finset.prod_congr rfl fun z _ => measure_congr (hBB z)]
  exact h A hA

end ChargeContinuity.B4
