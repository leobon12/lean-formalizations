import ChargeContinuity.B5Tail

/-!
# `StB5`, part 5: the coarse fields

`field_tail`: off a probability `Pr c C ε k`, for all `x` in the region at once: `g = X_k + f₀ = X_{k+1} + f₁` with `f₀, f₁ ≤ H_k(x) + ηεk` on `nr L k x`; `g = X` or `h`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B5
open Skel

variable {d : ℕ}

theorem addF_addF (h : Distr d) (a b : C(Space d, ℝ)) : addF (addF h a) b = addF h (a + b) := by
  change (h + HigherDimLQGMetric.ofCont a) + HigherDimLQGMetric.ofCont b = h + HigherDimLQGMetric.ofCont (a + b)
  rw [HigherDimLQGMetric.ofCont_add, add_assoc]

variable [NeZero d] {K : NoiseKernel d}

/-- the coarse fields `f₀`, `f₁` with `g = X_k + f₀ = X_{k+1} + f₁`, and their bound on `nr L k x` -/
def Fld {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d) (R₀ L δ : ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∃ f₀ f₁ : C(Space d, ℝ), g ω = addF (Xk S k ω) f₀ ∧ g ω = addF (Xk S (k + 1) ω) f₁ ∧
    ∀ x ∈ Metric.closedBall (0 : Space d) R₀, ∀ y ∈ nr L k x, f₀ y ≤ S.H 0 k x ω + δ ∧ f₁ y ≤ S.H 0 k x ω + δ

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem sharp_add (S : Setup K P) (j : ℕ) (ω : Ω) (f : C(Space d, ℝ)) (y : Space d) : (S.sharp j ω + f) y = S.H 0 (j : ℝ) y ω + f y := rfl

/-- the continuous part of `g = X` or `h` -/
theorem exists_split {S : Setup K P} {g : Ω → Distr d} (hg : IsXh S g) {F : Set (Space d)} {u : ℝ} (hu0 : 0 ≤ u) {ω : Ω} (h : ∀ x ∈ F, |S.G ω x| ≤ u) :
    ∃ f : C(Space d, ℝ), (∀ y ∈ F, f y ≤ u) ∧ ∀ j : ℕ, g ω = addF (Xk S j ω) (S.sharp j ω + f) := by
  obtain ⟨f, hf, hfg⟩ : ∃ f : C(Space d, ℝ), (∀ y ∈ F, f y ≤ u) ∧ g ω = addF (S.Hfine ω) f := by
    rcases hg with rfl | rfl
    · refine ⟨0, fun y _ => hu0, ?_⟩
      change _ = S.Hfine ω + HigherDimLQGMetric.ofCont 0
      rw [HigherDimLQGMetric.ofCont_zero, add_zero]
    · exact ⟨S.G ω, fun y hy => (le_abs_self _).trans (h y hy), A2.h_eq S ω⟩
  refine ⟨f, hf, fun j => ?_⟩
  have h1 : S.Hfine ω = addF (Xk S j ω) (S.sharp j ω) := A2.Hfine_eq S j ω
  rw [hfg, h1, addF_addF]

omit [NeZero d] in
theorem near_mem {R₀ L : ℝ} (hL : 0 ≤ L) {k : ℕ} {x y : Space d} (hx : x ∈ Metric.closedBall (0 : Space d) R₀) (hxy : ‖x - y‖ ≤ L * ((k : ℝ) + 1) ^ 2 * msh k) : y ∈ Metric.closedBall (0 : Space d) (R₀ + L * 4) := by
  rw [mem_closedBall_zero_iff] at hx ⊢
  have h1 := norm_sub_norm_le y x
  rw [norm_sub_rev] at h1
  have h2 := mul_le_mul_of_nonneg_left (sq_msh_le k) hL
  rw [← mul_assoc] at h2; linarith

theorem rad_le {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : L * ((k : ℝ) + 1) ^ 2 * msh k ≤ 2 * L * ((k : ℝ) + 1) ^ 2 * msh k ∧ L * ((k : ℝ) + 1) ^ 2 * msh k ≤ 2 * L * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * msh (k + 1) := by
  have h0 := msh_pos k
  have h1 : 0 ≤ L * ((k : ℝ) + 1) ^ 2 * msh k := by positivity
  refine ⟨by linarith, ?_⟩
  have h2 : msh (k + 1) = msh k * 2⁻¹ := pow_succ _ _
  have h3 : L * ((k : ℝ) + 1) ^ 2 * msh k ≤ L * ((k : ℝ) + 1 + 1) ^ 2 * msh k := by gcongr; linarith
  rw [h2]; push_cast; linarith

theorem fld_of_good {S : Setup K P} {g : Ω → Distr d} (hg : IsXh S g) {R₀ L u : ℝ} (hL : 0 ≤ L) (hu0 : 0 ≤ u) {k : ℕ} {ω : Ω} (h : Good S R₀ L u k ω)
    (hadd : ∀ x, S.H 0 (k + (1 : ℕ)) x ω = S.H 0 k x ω + S.H k (k + (1 : ℕ)) x ω) : Fld S g R₀ L (3 * u) k ω := by
  obtain ⟨f, hf, hs⟩ := exists_split hg hu0 h.coarse
  refine ⟨S.sharp (k : ℕ) ω + f, S.sharp ((k + 1 : ℕ) : ℝ≥0) ω + f, hs k, hs (k + 1), fun x hx y hy => ?_⟩
  have hxy : ‖x - y‖ ≤ L * ((k : ℝ) + 1) ^ 2 * msh k := by rw [← dist_eq_norm, dist_comm]; exact hy
  have h3 := hf y (near_mem hL hx hxy)
  have a1 := (abs_le.1 (h.osc x hx y (hxy.trans (rad_le hL k).1))).1
  have a2 := (abs_le.1 (h.osc' x hx y (hxy.trans (rad_le hL k).2))).1
  have a3 := (abs_le.1 (h.band x hx)).2
  have h5 := hadd x
  rw [sharp_add, sharp_add]
  rw [Nat.cast_add] at a2 ⊢
  constructor <;> linarith

end

theorem field_tail (K : NoiseKernel d) (hd : 2 ≤ d) (R₀ L η : ℝ) (hL : 0 ≤ L) (hη : 0 < η) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsXh S g → ∀ (ε : ℝ) (k : ℕ), 0 < ε →
    Off P (Pr c C ε k) (Fld S g R₀ L (η * (ε * k)) k) := by
  obtain ⟨c, C, hc, hC, h⟩ := good_tail K hd R₀ L (η / 3) (by positivity)
  refine ⟨c, C, hc, hC, fun {Ω _ P} S g hg ε k hε => (h S ε k hε).of_ae ?_⟩
  have := S.isProbabilityMeasure
  filter_upwards [NonposCharge.Proofs.ae_band_add S (Nat.cast_nonneg k) (by simp : (k : ℝ) ≤ (k : ℝ) + ((1 : ℕ) : ℝ))] with ω hadd hω
  have := fld_of_good hg hL (by positivity) hω hadd
  rwa [show 3 * (η / 3 * (ε * k)) = η * (ε * k) by ring] at this

end ChargeContinuity.B5
