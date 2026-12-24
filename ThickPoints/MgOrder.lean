import ThickPoints.SkelRT7
import ThickPoints.StatementCheckThreshold
import ThickPoints.StatementBCheck
import ThickPoints.StatementBCheckLogic
import ThickPoints.DaMain
import Mathlib

/-!
# Steps H13 and H14: the dimension, and `α_c(d)` has order `√d`; both from H12

`main_H13_of : StH12 → StH13`, `main_H14_of : StH12 → StH14`, and in the words of `Proofs.lean`:
`graphs_and_dim_of_H12` (all of Theorem 11.1), `alphaC_order_of_H12`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw)
open ThickPoints.RT7

namespace ThickPoints.Mg

universe u

variable {d : ℕ}

/-- **Theorem 11.1, both halves with the same constants**, from H12: word for word the statement `graphs_in_thick_sets` of `Proofs.lean`, for probability spaces in every universe. -/
theorem graphs_and_dim_of_H12 (h12 : StH12) : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c₁ ∧
    ∀ (d : ℕ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (_ : IsLogField h P) (ρ : SmoothDensity d),
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty →
        ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
          ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ thick ρ (h ω) (c₁ * √d) ∩ U) ∧
      (1 ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∀ α, 0 < α → α ≤ c₁ * √d →
        ((⌊c₀ * d⌋₊ : ℕ) : WithBot ℕ∞) ≤ coveringDim ↥(thick ρ (h ω) α ∩ U)) := by
  obtain ⟨c₀, c₁, h0, h01, h1, H⟩ := h12
  have H' := fun (d : ℕ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) (k : ℕ)
      (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ c₀ * d) => by
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hd1 : (1 : ℝ) < d := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have hd2 : 2 ≤ d := by exact_mod_cast hd1
    have := ST.isProbabilityMeasure_law hd2
    exact ST.ae_field hd2 (fun g c hg => by simpa only [ST.thick_addConst, id_eq] using hg) (H d _ (normLGFLaw d) id (ST.isLogField_id hd2) ρ k hk1 hk) hh
  refine ⟨c₀, c₁, h0, h01, h1, fun d Ω _ P _ h hh ρ => ⟨fun k hk1 hk => H' d P h hh ρ k hk1 hk, fun hd => ?_⟩⟩
  have hpos : 0 ≤ c₀ * d := by positivity
  have hfl : ((⌊c₀ * d⌋₊ : ℕ) : ℝ) ≤ c₀ * d := Nat.floor_le hpos
  have hkd : ⌊c₀ * d⌋₊ ≤ d := by
    have h2 : ((⌊c₀ * d⌋₊ : ℕ) : ℝ) ≤ d := hfl.trans (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    exact_mod_cast h2
  filter_upwards [H' d P h hh ρ ⌊c₀ * d⌋₊ ((Nat.one_le_floor_iff _).2 hd) hfl] with ω hω U hU hne α _ hα
  obtain ⟨a, r, f, hr, hf, hS⟩ := hω U hU hne
  exact Da.le_coveringDim_of_graph hkd hr hf fun v hv => ⟨ST.thick_antitone ρ (h ω) hα (hS v hv).1, (hS v hv).2⟩

/-- **H13, Theorem 11.1, the covering dimension.** -/
theorem main_H13_of (h12 : StH12) : StH13 := by
  obtain ⟨c₀, c₁, h0, h01, h1, H⟩ := graphs_and_dim_of_H12 h12
  exact ⟨c₀, c₁, h0, h01, h1, fun d Ω _ P _ h hh ρ hd => (H d P h hh ρ).2 hd⟩

/-- A graph over a segment is a connected set with two points. -/
theorem component_of_graph (hd : 1 ≤ d) {T : Set (Space d)} {a : Fin 1 → ℝ} {r : ℝ} {f : (Fin 1 → ℝ) → Fin (d - 1) → ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Icc a fun i => a i + r)) (hS : ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ T) : HasNonsingletonComponent T := by
  have hle : a ≤ fun i => a i + r := fun i => by simp only; linarith
  refine ST.hasNonsingletonComponent_iff.2 ⟨(fun v => graphPoint v (f v)) '' Icc a fun i => a i + r, image_subset_iff.2 hS,
    (convex_Icc _ _).isPreconnected.image _ (ST2.continuous_graphPoint.comp_continuousOn (continuousOn_id.prodMk hf)),
    _, mem_image_of_mem _ (left_mem_Icc.2 hle), _, mem_image_of_mem _ (right_mem_Icc.2 hle), fun h => ?_⟩
  have h1 := congrArg (fun z : Space d => z (Fin.castLE hd 0)) h
  simp only [ST2.graphPoint_fst] at h1
  linarith

/-- The lower bound in high dimensions: `c₁ √d ≤ α_c(d)` when `c₀ d ≥ 1`, if `α_c(d) ≠ 0`. -/
theorem lower_bound_of_H12 (h12 : StH12) : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ d : ℕ, 1 ≤ c₀ * d → 0 < alphaC d → c₁ * √d ≤ alphaC d := by
  obtain ⟨c₀, c₁, h0, h01, h1, H⟩ := h12
  refine ⟨c₀, c₁, h0, h1, fun d hd hα => ?_⟩
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have h2 : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    nlinarith
  have := ST.isProbabilityMeasure_law hd2
  have hmem : c₁ * √d ∈ {α : ℝ | ∀ ρ : SmoothDensity d, ∀ᵐ h ∂normLGFLaw d, HasNonsingletonComponent (thick ρ h α)} := fun ρ => by
    filter_upwards [H d _ (normLGFLaw d) id (ST.isLogField_id hd2) ρ 1 le_rfl (by simpa using hd)] with g hg
    obtain ⟨a, r, f, hr, hf, hS⟩ := hg univ isOpen_univ univ_nonempty
    exact component_of_graph (by omega) hr hf fun v hv => (hS v hv).1
  refine le_csSup ?_ hmem
  by_contra hb
  exact hα.ne' (Real.sSup_of_not_bddAbove hb)

/-- Finitely many positive numbers have a positive lower bound. -/
theorem finite_bound {f : ℕ → ℝ} (hf : ∀ d, 3 ≤ d → 0 < f d) (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ d, 3 ≤ d → d < N → c * √d ≤ f d := by
  induction N with
  | zero => exact ⟨1, one_pos, fun d _ h => absurd h (by omega)⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih
    by_cases hN : 3 ≤ N
    · have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < N by omega))
      refine ⟨min c (f N / √N), lt_min hc (div_pos (hf N hN) hs), fun d hd hdN => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hdN with h1 | rfl
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans (h d hd h1)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans (div_mul_cancel₀ _ hs.ne').le
    · exact ⟨c, hc, fun d hd hdN => h d hd (by omega)⟩

/-- **H14, `α_c(d)` has order `√d`.** -/
theorem main_H14_of (h12 : StH12) : StH14 := by
  intro hb
  obtain ⟨c₀, c₁, h0, h1, H⟩ := lower_bound_of_H12 h12
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / c₀)
  obtain ⟨c₂, h2, H2⟩ := finite_bound (fun d hd => (hb d hd).1) N
  refine ⟨min c₁ c₂, lt_min h1 h2, fun d hd => ⟨?_, ?_⟩⟩
  · rcases lt_or_ge d N with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans (H2 d hd h)
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans (H d ?_ (hb d hd).1)
      have h3 : 1 / c₀ ≤ d := hN.trans (by exact_mod_cast h)
      rwa [div_le_iff₀ h0, mul_comm] at h3
  · rw [← Real.sqrt_mul zero_le_two]
    exact (hb d hd).2.trans (Real.sqrt_le_sqrt (by linarith))

/-- The statement `alphaC_order` of `Proofs.lean`, from H12 and the bounds of Theorem 1.1. -/
theorem alphaC_order_of_H12 (h12 : StH12) (hb : ∀ d : ℕ, 3 ≤ d → 0 < alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1))) : alphaC =Θ[atTop] fun d : ℕ => √d := by
  obtain ⟨c, hc, h⟩ := main_H14_of h12 hb
  exact ST2.order_of_bounds hc ((eventually_ge_atTop 3).mono fun d hd => ⟨(h d hd).1, (hb d hd).2⟩)

end ThickPoints.Mg
