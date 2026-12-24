import ThickPoints.OmNet
import ThickPoints.OmGauss
import ThickPoints.GaMain

/-! # G10, part 4: symmetry, positivity of the covariance matrix, geometry of the crossing -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT2
open scoped ENNReal

namespace ThickPoints.Om

variable {d n : ℕ} {J : Type} [Fintype J]
variable {C κ A : ℝ} {N₁ M : ℕ} {c : Fin n → J → Space d} {χ : Fin n → J → Space d → ℝ} {D : Fin n → (Fin n → J → ℝ) → Space d → ℝ}
  {pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d}

/-- A star crossing of the grid by sites of the set `T` between two opposite sides. -/
def Cross (m : ℕ) (T : Fin (m + 1) × Fin (m + 1) → Prop) : Prop :=
  (∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).1 = 0 ∧ (γ r).1 = Fin.last m ∧ (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, T (γ i)) ∨
    ∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).2 = 0 ∧ (γ r).2 = Fin.last m ∧ (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, T (γ i)

/-- **Symmetry.** If `ι` preserves the probability and turns the colour `T` into the colour `T'`, and every site has one of the colours, then `T'` has a crossing with probability at least `1/2`. -/
theorem half_le_cross {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Ω → Ω} (hι : MeasurePreserving ι P P) {m : ℕ}
    {T T' : Ω → Fin (m + 1) × Fin (m + 1) → Prop} (hT : Measurable T) (h : ∀ ω v, T' ω v ∨ T ω v) (hsym : ∀ ω v, T (ι ω) v → T' ω v) :
    1 / 2 ≤ P.real {ω | Cross m (T' ω)} := by
  let S : Set (Fin (m + 1) × Fin (m + 1) → Prop) := {W | ∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).2 = 0 ∧ (γ r).2 = Fin.last m ∧ (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, W (γ i)}
  have hB : MeasurableSet (T ⁻¹' S) := hT (Set.toFinite S).measurableSet
  have h1 : P.real (T ⁻¹' S) ≤ P.real {ω | Cross m (T' ω)} := by
    rw [← hι.measureReal_preimage hB.nullMeasurableSet]
    refine measureReal_mono ?_
    rintro ω ⟨r, γ, h0, h1, h2, h3⟩
    exact Or.inr ⟨r, γ, h0, h1, h2, fun i hi => hsym ω _ (h3 i hi)⟩
  have h2 : (univ : Set Ω) ⊆ {ω | Cross m (T' ω)} ∪ T ⁻¹' S := by
    intro ω _
    have hG : StG1 := Ga.main_G1
    rcases hG m (T' ω) (T ω) (h ω) with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have h3 := (measureReal_mono (μ := P) h2).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h3
  linarith

/-- Sums over a finite set with a function extended by zero. -/
theorem sum_ext_zero (X : Finset (Space d)) (f : Space d → Space d → ℝ → ℝ → ℝ) (a : X → ℝ) [DecidablePred (· ∈ X)] :
    (∑ x ∈ X, ∑ y ∈ X, f x y (if hx : x ∈ X then a ⟨x, hx⟩ else 0) (if hy : y ∈ X then a ⟨y, hy⟩ else 0)) = ∑ x : X, ∑ y : X, f x y (a x) (a y) := by
  rw [← Finset.sum_coe_sort X]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort X]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dite_eq_left x.2, dite_eq_left y.2]

theorem sum_ext_zero' (X : Finset (Space d)) (f : Space d → ℝ) (a : X → ℝ) [DecidablePred (· ∈ X)] :
    (∑ x ∈ X, (if hx : x ∈ X then a ⟨x, hx⟩ else 0) * f x) = ∑ x : X, a x * f x := by
  rw [← Finset.sum_coe_sort X]
  exact Finset.sum_congr rfl fun x _ => by rw [dite_eq_left x.2]

/-- The set where a function chosen by a finite history lies below another one is measurable. -/
theorem measurable_colour {Ω B₀ X : Type*} [MeasurableSpace Ω] [MeasurableSpace B₀] [Countable B₀] [DiscreteMeasurableSpace B₀] {E : Type*} [MeasurableSpace E]
    {s : Ω → B₀} (hs : Measurable s) {H : Ω → X → ℝ} (hH : Measurable H) {Z : Ω → E} (hZ : Measurable Z) (pt : B₀ → X) {G : B₀ → E → ℝ} (hG : ∀ σ, Measurable (G σ)) :
    MeasurableSet {ω | H ω (pt (s ω)) ≤ G (s ω) (Z ω)} := by
  have h1 : Measurable fun sh : B₀ × (X → ℝ) => sh.2 (pt sh.1) := measurable_from_prod_countable_right fun σ => measurable_pi_apply (pt σ)
  have h2 : Measurable fun sz : B₀ × E => G sz.1 sz.2 := measurable_from_prod_countable_right fun σ => hG σ
  exact measurableSet_le (h1.comp (hs.prodMk hH)) (h2.comp (hs.prodMk hZ))

/-- The Gram bound makes the covariance matrix positive semidefinite. -/
theorem posSemidef_cov {K : Space d → ℝ} {N : ℕ} (X : Finset (Space d)) (h : ∀ a : Space d → ℝ, 0 ≤ ∑ x ∈ X, ∑ y ∈ X, a x * a y * bandCov K 0 N x y) :
    (Matrix.of fun x y : X => bandCov K 0 N x y).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun x y => ?_) fun a => ?_
  · simp [bandCov_symm]
  · have h1 := h fun x => if hx : x ∈ X then a ⟨x, hx⟩ else 0
    rw [sum_ext_zero X fun x y b b' => b * b' * bandCov K 0 N x y] at h1
    refine h1.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem abs_coord_le {x : Space d} (i : Fin d) : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i

/-- **Geometry.** The image of a crossing of the grid is a long chain. -/
theorem Surf.geom (hS : Surf C κ A N₁ M c χ D pos) (hd : 2 ≤ d) {η : Fin n → J → ℝ} (hη : ∀ k j, |η k j| ≤ A) {m' : ℕ} (hm' : 1 ≤ m') {ρ : ℝ}
    (hstep : 2 ^ (n + 1) * (4 / (m' : ℝ)) ≤ ρ) {T : Fin (m' + 1) × Fin (m' + 1) → Prop} (hT : Cross m' T) :
    ∃ (r : ℕ) (γ : ℕ → Fin (m' + 1) × Fin (m' + 1)), (∀ i, |pos n η (gp m' (γ 0)) i| ≤ 5 / 2) ∧ (∃ i, 7 / 2 ≤ |pos n η (gp m' (γ r)) i - pos n η (gp m' (γ 0)) i|) ∧
      (∀ i < r, ‖pos n η (gp m' (γ (i + 1))) - pos n η (gp m' (γ i))‖ ≤ ρ) ∧ ∀ i ≤ r, T (γ i) := by
  have hnear : ∀ v i, |pos n η (gp m' v) i - flat d (gp m' v) i| ≤ 1 / 10 := fun v i => by
    have h1 := abs_coord_le (x := pos n η (gp m' v) - flat d (gp m' v)) i
    exact h1.trans (hS.near _ hη _ (gp_mem hm' v))
  have hflat : ∀ v i, |flat d (gp m' v) i| ≤ 2 := by
    intro v i
    have h1 := gp_mem hm' v
    simp only [flat]
    split_ifs
    · exact abs_le.2 h1.1
    · exact abs_le.2 h1.2
    · norm_num
  have hlast : -2 + 4 * (m' : ℝ) / m' = 2 := by
    have : (m' : ℝ) ≠ 0 := by positivity
    field_simp; norm_num
  have hend : ∀ (i : Fin d) (v w : Fin (m' + 1) × Fin (m' + 1)), flat d (gp m' v) i = -2 → flat d (gp m' w) i = 2 → 7 / 2 ≤ |pos n η (gp m' w) i - pos n η (gp m' v) i| := by
    intro i v w hv hw
    have h1 := abs_le.1 (hnear v i)
    have h2 := abs_le.1 (hnear w i)
    rw [hv] at h1; rw [hw] at h2
    exact le_trans (by linarith [h1.2, h2.1]) (le_abs_self _)
  have hstart : ∀ v i, |pos n η (gp m' v) i| ≤ 5 / 2 := by
    intro v i
    have h1 := abs_le.1 (hnear v i)
    have h2 := abs_le.1 (hflat v i)
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hst : ∀ v w, StarNear v w → ‖pos n η (gp m' w) - pos n η (gp m' v)‖ ≤ ρ := fun v w h =>
    (hS.pos_lip _ hη _ _).trans (le_trans (mul_le_mul_of_nonneg_left (gp_near h) (by positivity)) hstep)
  rcases hT with ⟨r, γ, h0, h1, h2, h3⟩ | ⟨r, γ, h0, h1, h2, h3⟩
  · exact ⟨r, γ, hstart _, ⟨⟨0, by omega⟩, hend _ _ _ (by simp [flat, gp, h0]) (by simpa [flat, gp, h1] using hlast)⟩, fun i hi => hst _ _ (h2 i hi), h3⟩
  · exact ⟨r, γ, hstart _, ⟨⟨1, by omega⟩, hend _ _ _ (by simp [flat, gp, h0]) (by simpa [flat, gp, h1] using hlast)⟩, fun i hi => hst _ _ (h2 i hi), h3⟩

/-- **The compensator is large** at every point of the grid where the drift is large. -/
theorem Surf.comp_low (hS : Surf C κ A N₁ M c χ D pos) (hC : 0 ≤ C) (hA : 0 < A) {m : ℕ} (hm : 1 ≤ m) {K : Space d → ℝ} (hK : AvgOK K) {L τ b : ℝ} (hL : 2 ≤ L) (hτ : 0 < τ)
    (z : Fin n → J → ℝ) (u : ℝ × ℝ) (h : b ≤ drift χ D pos (reveal A m z) u) :
    τ * (b - n * (N₁ * (A * (2 * C / L) + A / m * C))) ≤
      ∑ k : Fin n, ∑ j, cut A (z k j) * (τ * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k (reveal A m z) y) (pos n (reveal A m z) u)) := by
  have h2 := hS.error hK hC hA.le hL (e := A / m) (by positivity) (η := reveal A m z) (ζ := fun k j => cut A (z k j)) (abs_reveal_le hA hm z) (fun k j => Gc.abs_cut_le hA.le _)
    (fun k j => Gc.abs_rounded_sub_le hA hm _) (pos n (reveal A m z) u)
  have h3 : ∑ k : Fin n, ∑ j, cut A (z k j) * (τ * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k (reveal A m z) y) (pos n (reveal A m z) u)) =
      τ * ∑ k : Fin n, ∑ j, cut A (z k j) * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k (reveal A m z) y) (pos n (reveal A m z) u) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ hτ.le
  have h4 := (abs_le.1 h2).1
  unfold drift at h
  linarith

end ThickPoints.Om
