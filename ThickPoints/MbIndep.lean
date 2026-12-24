import ThickPoints.SkelRT7
import Mathlib

/-!
# Step H8 (two starting points), part 1: independence of the bands

* `sig g I`, `indep_sig`: the gradients of the bands in `I` and in `I'` are independent if `I`, `I'` are disjoint.
* `measurable_walk`: `X_n` is a function of the gradients of the bands `i < n`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Mb

open ThickPoints.RT7

variable {d m : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The `σ`-algebra of the gradients of the bands with index in `I`. -/
@[reducible] def sig (g : ℕ → Space d → Ω → Space m) (I : Set ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (p : {p : ℕ × Space d × Space m // p.1 ∈ I}) => ⟪p.1.2.2, g p.1.1 p.1.2.1 ω⟫) inferInstance

omit mΩ in
theorem measurable_sig (g : ℕ → Space d → Ω → Space m) {I : Set ℕ} {i : ℕ} (hi : i ∈ I) (x : Space d) : Measurable[sig g I] (g i x) := by
  have h1 : ∀ t : Space m, Measurable[sig g I] fun ω => ⟪t, g i x ω⟫ := fun t =>
    @Measurable.comp Ω ({p : ℕ × Space d × Space m // p.1 ∈ I} → ℝ) ℝ (sig g I) _ _ (fun u => u ⟨(i, x, t), hi⟩) _ (measurable_pi_apply _) (comap_measurable _)
  suffices h : @Measurable Ω (Fin m → ℝ) (sig g I) _ fun ω a => g i x ω a from (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp h
  refine (@measurable_pi_iff Ω (Fin m) (fun _ => ℝ) (sig g I) _ _).2 fun a => ?_
  have := h1 (EuclideanSpace.single a 1)
  simpa [EuclideanSpace.inner_single_left] using this

theorem sig_le {P : Measure Ω} {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M : ℝ} {Z : ℕ → Space d → Ω → ℝ} {g : ℕ → Space d → Ω → Space m}
    (hB : BandSystem P j J ℓ₀ σ M Z g) (I : Set ℕ) : sig g I ≤ mΩ := by
  refine Measurable.comap_le (measurable_pi_iff.2 fun p => ?_)
  exact measurable_const.inner (hB.measG _ _)

/-- The gradients of different bands are independent. -/
theorem indep_sig {P : Measure Ω} {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M : ℝ} {Z : ℕ → Space d → Ω → ℝ} {g : ℕ → Space d → Ω → Space m}
    (hB : BandSystem P j J ℓ₀ σ M Z g) {I I' : Set ℕ} (hd : Disjoint I I') : Indep (sig g I) (sig g I') P := by
  let f : {p : ℕ × Space d × Space m // p.1 ∈ I} ⊕ {p : ℕ × Space d × Space m // p.1 ∈ I'} → ℕ × Space d × ℝ × Space m :=
    Sum.elim (fun p => (p.1.1, p.1.2.1, 0, p.1.2.2)) fun p => (p.1.1, p.1.2.1, 0, p.1.2.2)
  have hG := hB.gauss.comp_right f
  have hlin : ∀ i x t, lin Z g (i, x, 0, t) = fun ω => ⟪t, g i x ω⟫ := fun i x t => by ext ω; simp [lin]
  have he : lin Z g ∘ f = Sum.elim (fun (p : {p : ℕ × Space d × Space m // p.1 ∈ I}) ω => ⟪p.1.2.2, g p.1.1 p.1.2.1 ω⟫)
      (fun (p : {p : ℕ × Space d × Space m // p.1 ∈ I'}) ω => ⟪p.1.2.2, g p.1.1 p.1.2.1 ω⟫) := by
    ext (p | p) ω <;> simp [f, hlin]
  rw [he] at hG
  refine (IndepFun_iff_Indep _ _ _).1 (hG.indepFun_of_covariance_eq_zero (fun p => ?_) (fun p => ?_) fun p q => ?_)
  · exact (measurable_const.inner (hB.measG _ _)).aemeasurable
  · exact (measurable_const.inner (hB.measG _ _)).aemeasurable
  · have hne : p.1.1 ≠ q.1.1 := fun h => Set.disjoint_left.1 hd p.2 (h ▸ q.2)
    have := hB.uncorr _ _ hne p.1.2.1 q.1.2.1 0 0 p.1.2.2 q.1.2.2
    rwa [hlin, hlin] at this

theorem continuous_phi : Continuous (phi : Space m → Space m) := by
  unfold phi
  exact ((continuous_const.add continuous_norm).inv₀ fun w => (by positivity : (0 : ℝ) < 1 + ‖w‖).ne').smul continuous_id

omit mΩ in
/-- `g_i` at a random point known from the same `σ`-algebra. -/
theorem measurable_at (g : ℕ → Space d → Ω → Space m) (hc : ∀ i ω, Continuous fun x => g i x ω) {I : Set ℕ} {i : ℕ} (hi : i ∈ I) {X : Ω → Space d}
    (hX : Measurable[sig g I] X) : Measurable[sig g I] fun ω => g i (X ω) ω := by
  have h := @measurable_uncurry_of_continuous_of_measurable Ω (Space m) (Space d) _ _ _ _ _ _ _ _ _ (sig g I) (g i) (hc i) (measurable_sig g hi)
  have h2 : @Measurable Ω (Space d × Ω) (sig g I) (@Prod.instMeasurableSpace _ _ _ (sig g I)) fun ω => (X ω, ω) :=
    Measurable.prodMk hX (@measurable_id Ω (sig g I))
  exact @Measurable.comp Ω (Space d × Ω) (Space m) (sig g I) (@Prod.instMeasurableSpace _ _ _ (sig g I)) _ (Function.uncurry (g i)) (fun ω => (X ω, ω)) h h2

omit mΩ in
/-- `X_n` is a function of the gradients of the bands `i < n`. -/
theorem measurable_walk (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ θ : ℝ) (g : ℕ → Space d → Ω → Space m) (hc : ∀ i ω, Continuous fun x => g i x ω)
    (x : Space d) (n : ℕ) : ∀ i ≤ n, Measurable[sig g (Iio n)] fun ω => walk j J ℓ₀ θ g x ω i := by
  intro i
  induction i with
  | zero => exact fun _ => @measurable_const _ _ _ (sig g (Iio n)) x
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := measurable_at g hc (I := Iio n) (i := i) (by simp only [mem_Iio]; omega) h1
    have h3 : Measurable fun w : Space m => (θ * ell J ℓ₀ i) • j (phi ((√m)⁻¹ • w)) := by
      have hφ := continuous_phi (m := m)
      have hj := j.continuous
      exact Continuous.measurable (by fun_prop)
    exact Measurable.add h1 (h3.comp h2)

end ThickPoints.Mb
