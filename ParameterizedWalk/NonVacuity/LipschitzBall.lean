import BouRabeeGwynne.LipschitzDomain
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-vacuity: balls are BRG Lipschitz domains

A ball is a bounded connected Lipschitz domain in the sense of `BouRabeeGwynne.IsLipschitzDomain`, so the standing
setting `StandingDomains` of the frozen statements can be met. The theorem is also what the walk theorems need to
apply the `L^∞` theorems on balls (blueprint W4, input (L), with `(U, D) = (B', D')`).

In the chart at `p` of the sphere of radius `ρ` around `c`, the vertical axis points to the centre, and the ball is
the strict epigraph of `q ↦ ρ - √(ρ² - min(‖q‖, ρ/2)²)` in the cylinder of radius `ρ/2` and half-height `ρ/2`.
-/

open Set Metric
open scoped RealInnerProductSpace NNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The profile of the sphere of radius `ρ`, cut off at `ρ/2`. -/
noncomputable def sphereProfile (ρ s : ℝ) : ℝ := ρ - √(ρ ^ 2 - min s (ρ / 2) ^ 2)

lemma half_le_sqrt {ρ a : ℝ} (hρ : 0 < ρ) (ha0 : 0 ≤ a) (ha : a ≤ ρ / 2) : ρ / 2 ≤ √(ρ ^ 2 - a ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- The square-root profile is `1`-Lipschitz on `[0, ρ/2]`. -/
lemma abs_sqrt_sub_sqrt_le {ρ a b : ℝ} (hρ : 0 < ρ) (ha0 : 0 ≤ a) (ha : a ≤ ρ / 2) (hb0 : 0 ≤ b)
    (hb : b ≤ ρ / 2) : |√(ρ ^ 2 - a ^ 2) - √(ρ ^ 2 - b ^ 2)| ≤ |a - b| := by
  have hA := half_le_sqrt hρ ha0 ha
  have hB := half_le_sqrt hρ hb0 hb
  have hAs : √(ρ ^ 2 - a ^ 2) ^ 2 = ρ ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hBs : √(ρ ^ 2 - b ^ 2) ^ 2 = ρ ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  set A := √(ρ ^ 2 - a ^ 2)
  set B := √(ρ ^ 2 - b ^ 2)
  have hsum : 0 < A + B := by linarith
  have hprod : |A - B| * (A + B) = |a - b| * (a + b) := by
    have h1 : (A - B) * (A + B) = (b - a) * (b + a) := by nlinarith
    calc |A - B| * (A + B) = |(A - B) * (A + B)| := by rw [abs_mul, abs_of_pos hsum]
      _ = |(b - a) * (b + a)| := by rw [h1]
      _ = |a - b| * (a + b) := by
        rw [abs_mul, abs_sub_comm b a, abs_of_nonneg (by linarith : 0 ≤ b + a), add_comm b a]
  refine le_of_mul_le_mul_right ?_ hsum
  rw [hprod]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma lipschitzWith_sphereProfile {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith 1 fun q : Euc (d - 1) => sphereProfile ρ ‖q‖ := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  simp only [NNReal.coe_one, one_mul, sphereProfile, Real.dist_eq]
  have hmin : |min ‖q‖ (ρ / 2) - min ‖q'‖ (ρ / 2)| ≤ dist q q' := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le q q'
  have hbd := abs_sqrt_sub_sqrt_le hρ (le_min (norm_nonneg q) (by positivity)) (min_le_right ‖q‖ (ρ / 2))
    (le_min (norm_nonneg q') (by positivity)) (min_le_right ‖q'‖ (ρ / 2))
  calc |ρ - √(ρ ^ 2 - min ‖q‖ (ρ / 2) ^ 2) - (ρ - √(ρ ^ 2 - min ‖q'‖ (ρ / 2) ^ 2))|
      = |√(ρ ^ 2 - min ‖q‖ (ρ / 2) ^ 2) - √(ρ ^ 2 - min ‖q'‖ (ρ / 2) ^ 2)| := by
        rw [← abs_neg]
        congr 1
        ring
    _ ≤ _ := hbd.trans hmin

/-- The norm of the cylinder coordinates. -/
lemma norm_sq_cylinderCoordinates (q : Euc (d - 1)) (t : ℝ) :
    ‖cylinderCoordinates q t‖ ^ 2 = t ^ 2 + ‖q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  simp [cylinderCoordinates]

/-- **Balls are Lipschitz domains** in the sense of BRG. -/
theorem isLipschitzDomain_ball (hd : 1 ≤ d) (c : Euc d) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLipschitzDomain (ball c ρ) := by
  refine ⟨⟨isOpen_ball, ⟨c, mem_ball_self hρ⟩, (convex_ball c ρ).isPreconnected⟩, fun p hp => ?_⟩
  rw [frontier_ball c hρ.ne'] at hp
  have hpc : ‖p - c‖ = ρ := by simpa [dist_eq_norm] using hp
  -- the unit vector from `p` to the centre, as the vertical vector of an orthonormal basis
  set e : Euc d := (ρ⁻¹ : ℝ) • (c - p) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_sub_rev, hpc, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hcard : Module.finrank ℝ (Euc d) = Fintype.card (Option (Fin (d - 1))) := by
    simp only [finrank_euclideanSpace_fin, Fintype.card_option, Fintype.card_fin]
    omega
  have hv : Orthonormal ℝ (({none} : Set (Option (Fin (d - 1)))).domRestrict fun _ => e) := by
    refine ⟨fun i => hen, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbnone : b none = e := hb none rfl
  refine ⟨ρ / 2, ρ / 2, by positivity, by positivity, b.repr, fun q => sphereProfile ρ ‖q‖, 1,
    lipschitzWith_sphereProfile hρ, ?_, ?_, ?_⟩
  · have h0 : min (0 : ℝ) (ρ / 2) = 0 := min_eq_left (by positivity)
    simp [sphereProfile, h0, Real.sqrt_sq hρ.le]
  · intro q hq
    have hmin : min ‖q‖ (ρ / 2) = ‖q‖ := min_eq_left hq.le
    have hsq := half_le_sqrt hρ (norm_nonneg q) hq.le
    have hle : √(ρ ^ 2 - ‖q‖ ^ 2) ≤ ρ := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hρ.le, by nlinarith [sq_nonneg ‖q‖]⟩
    have hstrict : ρ / 2 < √(ρ ^ 2 - ‖q‖ ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith [norm_nonneg q]
    simp only [sphereProfile, hmin]
    rw [abs_lt]
    constructor <;> linarith
  · intro q t hq ht
    obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
    set z : Euc d := b.repr.symm (cylinderCoordinates q t) with hz
    have hinner : inner ℝ e z = t := by
      rw [← hbnone, ← OrthonormalBasis.repr_apply_apply, hz, LinearIsometryEquiv.apply_symm_apply]
      rfl
    have hznorm : ‖z‖ ^ 2 = t ^ 2 + ‖q‖ ^ 2 := by
      rw [hz, LinearIsometryEquiv.norm_map, norm_sq_cylinderCoordinates]
    have hvec : p - c = (-ρ) • e := by
      rw [he, smul_smul]
      have : -ρ * ρ⁻¹ = -1 := by field_simp
      rw [this]
      simp
    have hdist : ‖p + z - c‖ ^ 2 = ρ ^ 2 - 2 * ρ * t + t ^ 2 + ‖q‖ ^ 2 := by
      have h1 : p + z - c = (p - c) + z := by abel
      rw [h1, norm_add_sq_real, hpc, hznorm, hvec, inner_smul_left, hinner]
      simp
      ring
    have hmin : min ‖q‖ (ρ / 2) = ‖q‖ := min_eq_left hq.le
    have hrad : 0 ≤ ρ - t := by linarith
    simp only [sphereProfile, hmin, mem_ball, dist_eq_norm]
    have hiff1 : ‖p + z - c‖ < ρ ↔ ‖p + z - c‖ ^ 2 < ρ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) hρ.le).symm
    have hiff2 : ρ - √(ρ ^ 2 - ‖q‖ ^ 2) < t ↔ (ρ - t) ^ 2 < ρ ^ 2 - ‖q‖ ^ 2 := by
      rw [← Real.lt_sqrt hrad]
      constructor <;> intro h <;> linarith
    rw [hiff1, hiff2, hdist]
    constructor <;> intro h <;> nlinarith

end ParameterizedWalk
