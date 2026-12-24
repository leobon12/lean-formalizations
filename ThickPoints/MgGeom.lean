import ThickPoints.SkelRT7
import ThickPoints.StatementBCheck
import Mathlib

/-!
# Step H12, the geometry: the splitting `ℝ^d = ℝ^k × ℝ^{d-k}`

`exists_split`: the two embeddings are linear isometries (for `k ≤ d`). `graph_of_section`: from `X(v) = c + ℓ hor v + ver (Y v)`, `v ∈ [-1,1]^k`, to a graph over a closed cube of side `2ℓ`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open ThickPoints.RT7 (box IsSplit)

namespace ThickPoints.Mg

variable {d k : ℕ}

theorem norm_graphPoint_sq (hk : k ≤ d) (v : Space k) (w : Space (d - k)) :
    ‖(graphPoint (fun i => v i) (fun i => w i) : Space d)‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let G : ℕ → ℝ := fun n => if h : n < k then v ⟨n, h⟩ ^ 2 else if h : n - k < d - k then w ⟨n - k, h⟩ ^ 2 else 0
  have h1 : ∀ i : Fin d, (graphPoint (fun i => v i) (fun i => w i) : Space d) i ^ 2 = G i.1 := fun i => by
    by_cases h : i.1 < k
    · simp [graphPoint, G, h]
    · have h2 : i.1 - k < d - k := by omega
      simp [graphPoint, G, h, h2]
  have h2 : ∀ i : Fin k, v i ^ 2 = G i.1 := fun i => by simp [G]
  have h3 : ∀ i : Fin (d - k), w i ^ 2 = G (k + i.1) := fun i => by simp [G]
  simp only [h1, h2, h3]
  rw [Fin.sum_univ_eq_sum_range G d, Fin.sum_univ_eq_sum_range G k, Fin.sum_univ_eq_sum_range (fun i => G (k + i)) (d - k),
    ← Finset.sum_range_add, Nat.add_sub_cancel' hk]

/-- The horizontal and the vertical embedding exist. -/
theorem exists_split (hk : k ≤ d) : ∃ (hor : Space k →ₗᵢ[ℝ] Space d) (ver : Space (d - k) →ₗᵢ[ℝ] Space d), IsSplit hor ver := by
  refine ⟨⟨⟨⟨fun v => graphPoint (fun i => v i) 0, fun v w => ?_⟩, fun c v => ?_⟩, fun v => ?_⟩,
    ⟨⟨⟨fun w => graphPoint (k := k) 0 fun i => w i, fun v w => ?_⟩, fun c v => ?_⟩, fun w => ?_⟩, fun v => rfl, fun w => rfl⟩
  · ext i; by_cases h : i.1 < k <;> simp [graphPoint, h]
  · ext i; by_cases h : i.1 < k <;> simp [graphPoint, h]
  · have h := norm_graphPoint_sq hk v 0
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  · ext i; by_cases h : i.1 < k <;> simp [graphPoint, h]
  · ext i; by_cases h : i.1 < k <;> simp [graphPoint, h]
  · have h := norm_graphPoint_sq hk 0 w
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem isCompact_box (k : ℕ) : IsCompact (box k) := by
  have h : box k = (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph ⁻¹' (Icc (fun _ => -1) fun _ => 1) := by
    ext v; simp only [box, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]; exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_Icc

/-- The image of the unit cube under `v ↦ c + ℓ (v,0) + (0,Y v)` is a graph over a closed cube of side `2ℓ`. -/
theorem graph_of_section (hk : k ≤ d) {hor : Space k →ₗᵢ[ℝ] Space d} {ver : Space (d - k) →ₗᵢ[ℝ] Space d} (hs : IsSplit hor ver)
    (c : Space d) {ℓ : ℝ} (hℓ : 0 < ℓ) {Y : Space k → Space (d - k)} (hY : ContinuousOn Y (box k)) {S : Set (Space d)}
    (hS : ∀ v ∈ box k, c + ℓ • hor v + ver (Y v) ∈ S) :
    ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
      ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ S := by
  let q : (Fin k → ℝ) → Space k := fun v => WithLp.toLp 2 fun i => ℓ⁻¹ * (v i - c (Fin.castLE hk i))
  have hq : Continuous q := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  have hmem : ∀ v ∈ Icc (fun i => c (Fin.castLE hk i) - ℓ) (fun i => c (Fin.castLE hk i) - ℓ + 2 * ℓ), q v ∈ box k := fun v hv i => by
    have h1 := hv.1 i
    have h2 := hv.2 i
    simp only at h1 h2
    change |ℓ⁻¹ * (v i - c (Fin.castLE hk i))| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.2 hℓ), inv_mul_le_iff₀ hℓ, mul_one, abs_le]
    constructor <;> linarith
  refine ⟨fun i => c (Fin.castLE hk i) - ℓ, 2 * ℓ, fun v i => c ⟨k + i.1, by omega⟩ + Y (q v) i, by positivity, ?_, fun v hv => ?_⟩
  · refine continuousOn_pi.2 fun i => continuousOn_const.add ?_
    exact (EuclideanSpace.proj i : Space (d - k) →L[ℝ] ℝ).continuous.comp_continuousOn (hY.comp hq.continuousOn hmem)
  · convert hS (q v) (hmem v hv) using 1
    rw [hs.1, hs.2]
    ext i
    by_cases h : i.1 < k
    · have h1 : Fin.castLE hk ⟨i.1, h⟩ = i := rfl
      simp only [graphPoint, h, dite_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, q, h1]
      field_simp
      ring
    · have h1 : (⟨k + (i.1 - k), by omega⟩ : Fin d) = i := Fin.ext (by simp only; omega)
      simp only [graphPoint, h, dite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, h1]
      ring

end ThickPoints.Mg
