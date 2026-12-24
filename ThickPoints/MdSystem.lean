import ThickPoints.SkelRT7
import HigherDimLFPP.Field.WhiteNoise
import HigherDimLQGMetric.WNSplit.Generic

/-!
# Step H10, first part: a `BandSystem` from vectors in the white-noise space

`u i x` are the vectors of the bands `Z_i(x) = W(u i x)`, `v i x t` (linear in `t`) those of `⟪t, g_i(x)⟫ = W(v i x t)`. All clauses of `BandSystem` are inner products.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric ThickPoints.RT7
open scoped RealInnerProductSpace

namespace ThickPoints.Md

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- A vector-valued continuous version with given linear pairings. -/
theorem exists_gradient_version (hW : IsWhiteNoise P W) {v : Space d → Space m →ₗ[ℝ] WhiteNoiseIndex d} {M : ℝ} (hv : ∀ x x' t, ‖v x t - v x' t‖ ≤ M * ‖t‖ * ‖x - x'‖) :
    ∃ g : Space d → Ω → Space m, (∀ ω, Continuous fun x => g x ω) ∧ (∀ x, Measurable (g x)) ∧ ∀ x t, (fun ω => ⟪t, g x ω⟫) =ᵐ[P] W (v x t) := by
  have h1 : ∀ l : Fin m, ∃ Y : Space d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧ (∀ x, Measurable (Y x)) ∧ ∀ x, (fun ω => Y x ω) =ᵐ[P] W (v x (EuclideanSpace.single l 1)) := fun l =>
    HigherDimLQGMetric.wns_exists_version hW (c := M ^ 2) (sq_nonneg _) fun x x' => by
      have h := hv x x' (EuclideanSpace.single l 1)
      rw [PiLp.norm_single, norm_one, mul_one] at h
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  choose Y hYc hYm hY using h1
  refine ⟨fun x ω => WithLp.toLp 2 fun l => Y l x ω, fun ω => ?_, fun x => ?_, fun x t => ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => hYc l ω)
  · exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun l => hYm l x)
  · have h2 : v x t = ∑ l, t l • v x (EuclideanSpace.single l 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr t]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rw [h2]
    filter_upwards [hW.sum_smul_ae (fun l => v x (EuclideanSpace.single l 1)) fun l => t l, ae_all_iff.2 fun l => hY l x] with ω h3 h4
    rw [h3]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← h4]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The vector of `s Z_i(x) + ⟪t, g_i(x)⟫`. -/
def linVec (u : ℕ → Space d → WhiteNoiseIndex d) (v : ℕ → Space d → Space m →ₗ[ℝ] WhiteNoiseIndex d) (p : ℕ × Space d × ℝ × Space m) : WhiteNoiseIndex d :=
  p.2.2.1 • u p.1 p.2.1 + v p.1 p.2.1 p.2.2.2

variable {u : ℕ → Space d → WhiteNoiseIndex d} {v : ℕ → Space d → Space m →ₗ[ℝ] WhiteNoiseIndex d} {Z : ℕ → Space d → Ω → ℝ} {g : ℕ → Space d → Ω → Space m}

theorem lin_ae_eq (hW : IsWhiteNoise P W) (hZ : ∀ i x, Z i x =ᵐ[P] W (u i x)) (hg : ∀ i x t, (fun ω => ⟪t, g i x ω⟫) =ᵐ[P] W (v i x t)) (p : ℕ × Space d × ℝ × Space m) :
    lin Z g p =ᵐ[P] W (linVec u v p) := by
  filter_upwards [hZ p.1 p.2.1, hg p.1 p.2.1 p.2.2.2, hW.add_ae (p.2.2.1 • u p.1 p.2.1) (v p.1 p.2.1 p.2.2.2), hW.smul_ae p.2.2.1 (u p.1 p.2.1)] with ω h1 h2 h3 h4
  rw [lin, linVec, h1, h2, h3, h4]

theorem cov_congr {X X' Y Y' : Ω → ℝ} (h : X =ᵐ[P] X') (h' : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae h, integral_congr_ae h']
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with ω h1 h2
  rw [h1, h2]

/-- **The band system of a family of vectors.** -/
theorem bandSystem_of_vectors (hW : IsWhiteNoise P W) {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M : ℝ}
    (cZ : ∀ i ω, Continuous fun x => Z i x ω) (cg : ∀ i ω, Continuous fun x => g i x ω) (mZ : ∀ i x, Measurable (Z i x)) (mg : ∀ i x, Measurable (g i x))
    (hZ : ∀ i x, Z i x =ᵐ[P] W (u i x)) (hg : ∀ i x t, (fun ω => ⟪t, g i x ω⟫) =ᵐ[P] W (v i x t))
    (h0 : ∀ i i', i ≠ i' → ∀ x x' t t', ⟪u i x, u i' x'⟫ = 0 ∧ ⟪u i x, v i' x' t'⟫ = 0 ∧ ⟪v i x t, u i' x'⟫ = 0 ∧ ⟪v i x t, v i' x' t'⟫ = 0)
    (hs : ∀ i x x' y t t', ⟪u i (x + y), u i (x' + y)⟫ = ⟪u i x, u i x'⟫ ∧ ⟪v i (x + y) t, u i (x' + y)⟫ = ⟪v i x t, u i x'⟫ ∧ ⟪v i (x + y) t, v i (x' + y) t'⟫ = ⟪v i x t, v i x' t'⟫)
    (h1 : ∀ i x, ‖u i x‖ ^ 2 = J * Real.log 2) (h2 : ∀ i x t, ‖v i x t‖ ^ 2 = σ ^ 2 * ‖t‖ ^ 2)
    (h3 : ∀ i x x' t, ‖v i x t - v i x' t‖ ≤ M * ‖t‖ * ‖x - x'‖ / ell J ℓ₀ i)
    (h4 : ∀ i x t w, |⟪v i x t, u i (x + j w)⟫ - σ ^ 2 / ell J ℓ₀ i * ⟪t, w⟫| ≤ σ * M * ‖t‖ * ‖w‖ ^ 2 / (2 * ell J ℓ₀ i ^ 2)) :
    BandSystem P j J ℓ₀ σ M Z g := by
  have hl := lin_ae_eq hW hZ hg
  have hc : ∀ p q, cov[lin Z g p, lin Z g q; P] = ⟪linVec u v p, linVec u v q⟫ := fun p q => by rw [cov_congr (hl p) (hl q), hW.cov_eq]
  refine ⟨cZ, cg, mZ, mg, ?_, fun p => ?_, fun i i' hi x x' s s' t t' => ?_, fun i x x' y s s' t t' => ?_, fun i x => ?_, fun i x t => ?_, fun i x x' t => ?_, fun i x t w => ?_⟩
  · exact (hW.isGaussianProcess_comp (linVec u v)).congr fun p => (hl p).symm
  · rw [integral_congr_ae (hl p), hW.integral_eq_zero]
  · obtain ⟨e1, e2, e3, e4⟩ := h0 i i' hi x x' t t'
    simp only [hc, linVec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e1, e2, e3, e4, mul_zero, add_zero]
  · obtain ⟨e1, e2, e3⟩ := hs i x x' y t t'
    obtain ⟨-, e4, -⟩ := hs i x' x y t' t
    have e5 : ⟪u i (x + y), v i (x' + y) t'⟫ = ⟪u i x, v i x' t'⟫ := by
      rw [real_inner_comm (v i (x' + y) t') (u i (x + y)), e4, real_inner_comm (v i x' t') (u i x)]
    simp only [hc, linVec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e1, e2, e3, e5]
  · rw [variance_congr (hZ i x), hW.variance_eq, h1]
  · rw [variance_congr (hg i x t), hW.variance_eq, h2]
  · have e : (fun ω => ⟪t, g i x ω - g i x' ω⟫) =ᵐ[P] W (v i x t - v i x' t) := by
      filter_upwards [hg i x t, hg i x' t, hW.sub_ae (v i x t) (v i x' t)] with ω e1 e2 e3
      rw [inner_sub_right, e1, e2, e3]
    rw [variance_congr e, hW.variance_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h3 i x x' t) 2
  · rw [cov_congr (hg i x t) (hZ i (x + j w)), hW.cov_eq]
    exact h4 i x t w

end ThickPoints.Md
