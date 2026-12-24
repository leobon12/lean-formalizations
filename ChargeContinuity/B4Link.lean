import ChargeContinuity.B4Lat

/-!
# `StB4`, part 2: the child of a main site and the next level, one realization

`link_core` is the statement with `h = 2^{-k}` and `K = (k+1)²` as free numbers, `link_of_clusterBound` the clause `Routed.link`.
-/

set_option autoImplicit false

open Relation HigherDimLFPP.Perc StrongConfluence
open PositiveQMetric (Space)

namespace ChargeContinuity.B4

variable {d : ℕ}

theorem ceil_arith {ℓ α A h K t : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) (H : ℓ * (h / 2) * t ≤ 3 * (A * (K * h)) + α * (ℓ * h) / 2) : t ≤ 6 * A / ℓ * K + α := by
  have hs : 0 < ℓ * (h / 2) := by positivity
  refine le_of_mul_le_mul_left (H.trans_eq ?_) hs
  field_simp; ring

theorem radius_arith {ℓ α A h K : ℝ} (hℓ : 0 < ℓ) : ℓ * (h / 2) * (6 * A / ℓ * K + α + 1 + K) = 3 * (A * (K * h)) + α * (ℓ * h) / 2 + ℓ * h / 2 + ℓ * (K * h) / 2 := by
  field_simp; ring

theorem child_near {ℓ α h ρ : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) {a v : Zd d} (hα : ∀ i, |(a i : ℝ)| ≤ α) {x : Fin d → ℝ} (hv : ∀ i, |ℓ * h * v i - x i| ≤ ρ) (i : Fin d) : |ℓ * (h / 2) * (child a v i : ℝ) - x i| ≤ ρ + α * (ℓ * h) / 2 := by
  have h2 : ℓ * (h / 2) * (child a v i : ℝ) - x i = (ℓ * h * v i - x i) + ℓ * h / 2 * a i := by
    simp only [child, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have h3 : |ℓ * h / 2 * (a i : ℝ)| ≤ ℓ * h / 2 * α := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (hα i) (by positivity)
  rw [h2]; linarith [abs_add_le (ℓ * h * v i - x i) (ℓ * h / 2 * a i), hv i]

/-- a site of the box near `x` -/
theorem of_near {F : Set (Zd d)} {M : ℕ} {s ρ b : ℝ} (hs : 0 < s) {x : Fin d → ℝ} (hV : ∀ i, |x i| ≤ b) (hM : b + ρ ≤ s * M) {z : Zd d} (hz : ∀ i, |s * z i - x i| ≤ ρ) (h : z ∈ ext F M) : z ∈ F :=
  of_inside h fun i => by
    have h7 : |s * z i| ≤ s * M := by linarith [hV i, hz i, abs_sub_abs_le_abs_sub (s * z i) (x i)]
    rw [abs_mul, abs_of_pos hs] at h7
    exact_mod_cast le_of_mul_le_mul_left h7 hs

theorem child_main (hd : 2 ≤ d) {ℓ A b h K R : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) {m : ℕ} (hm : (m : ℝ) = K) {a : Zd d} {E O' : Set (Zd d)} {M M' : ℕ}
    (hch : ∀ z ∈ E, child a z ∈ O' ∧ ∀ w, LAdj (child a z) w → w ∈ O') {x : Fin d → ℝ} (hV : ∀ i, |x i| ≤ b) (hR : A * (K * h) + (ℓ * (K * h) + ℓ * h) ≤ R) (hM : b + R ≤ ℓ * h * M)
    (cO' : Lat.ClusterBound (ext O' M') m) {v : Zd d} (hv : v ∈ mainSites E M) (hvx : ∀ i, |ℓ * h * v i - x i| ≤ A * (K * h)) : child a v ∈ mainSites O' M' := by
  have hs : 0 < ℓ * h := by positivity
  refine child_mem_infComp hd a (ext_fin _ _) cO' hv fun z hz hzv => ?_
  have hzE : z ∈ E := of_near hs hV hM (fun i => ?_) hz
  · exact ⟨Or.inl (hch z hzE).1, fun u hu => Or.inl ((hch z hzE).2 u hu)⟩
  · have h1 : |(z i : ℝ) - v i| ≤ (m : ℝ) + 1 := by exact_mod_cast hzv i
    rw [hm] at h1
    have h2 : |ℓ * h * z i - ℓ * h * v i| ≤ ℓ * h * (K + 1) := by rw [← mul_sub, abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left h1 hs.le
    have h5 : ℓ * h * (K + 1) = ℓ * (K * h) + ℓ * h := by ring
    linarith [abs_sub_le (ℓ * h * z i) (ℓ * h * v i) (x i), hvx i]

theorem link_core (hd : 2 ≤ d) {ℓ α A b h K R : ℝ} (hℓ : 0 < ℓ) (hA0 : 0 ≤ A) (hα0 : 0 ≤ α) (hh : 0 < h) (hK : 1 ≤ K) {m : ℕ} (hm : (m : ℝ) = K) {a : Zd d} (hα : ∀ i, |(a i : ℝ)| ≤ α) {O' : Set (Zd d)} {M' : ℕ}
    {x : Fin d → ℝ} (hV : ∀ i, |x i| ≤ b) (hR : R = 4 * (A * (K * h)) + α * (ℓ * (K * h)) + 2 * (ℓ * (K * h))) (hM' : b + R ≤ ℓ * (h / 2) * M') (cO' : Lat.ClusterBound (ext O' M') m) {v w : Zd d} (hc : child a v ∈ mainSites O' M') (hw : w ∈ mainSites O' M')
    (hvx : ∀ i, |ℓ * h * v i - x i| ≤ A * (K * h)) (hwx : ∀ i, |ℓ * (h / 2) * w i - x i| ≤ 2 * (A * (K * h))) :
    ∃ γ, OpenPath O' (child a v) w γ ∧ γ.length ≤ 3 ^ d * (d * ⌈6 * A / ℓ * K + α⌉₊ + 1) * (m + 1) ∧ ∀ z ∈ γ, ∀ i, |ℓ * (h / 2) * z i - x i| ≤ R := by
  have hs' : 0 < ℓ * (h / 2) := by positivity
  have hKh : h ≤ K * h := le_mul_of_one_le_left hh.le hK
  have e1 : ℓ * h ≤ ℓ * (K * h) := mul_le_mul_of_nonneg_left hKh hℓ.le
  have e5 : α * (ℓ * h) ≤ α * (ℓ * (K * h)) := mul_le_mul_of_nonneg_left e1 hα0
  have e2 : 0 ≤ ℓ * (K * h) := by positivity
  have hcx := child_near hℓ hh hα hvx
  have hcw : ∀ i, |(child a v i : ℝ) - w i| ≤ ⌈6 * A / ℓ * K + α⌉₊ := fun i => by
    refine (ceil_arith hℓ hh ?_).trans (Nat.le_ceil _)
    have h1 := hcx i
    have h2 := hwx i
    have h3 : ℓ * (h / 2) * |(child a v i : ℝ) - w i| = |ℓ * (h / 2) * (child a v i : ℝ) - ℓ * (h / 2) * w i| := by rw [← mul_sub, abs_mul, abs_of_pos hs']
    rw [h3]
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hn : (⌈6 * A / ℓ * K + α⌉₊ : ℝ) ≤ 6 * A / ℓ * K + α + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine exists_route hd cO' hc hw hs' hcx hcw ?_ fun i => by linarith [hV i]
  have h5 : ℓ * (h / 2) * ((⌈6 * A / ℓ * K + α⌉₊ : ℝ) + (m : ℝ)) ≤ ℓ * (h / 2) * (6 * A / ℓ * K + α + 1 + K) := mul_le_mul_of_nonneg_left (by linarith) hs'.le
  rw [radius_arith hℓ] at h5
  linarith

theorem rad_eq (ℓ α A K h : ℝ) : Rad ℓ α A * K * h = 4 * (A * (K * h)) + α * (ℓ * (K * h)) + 2 * (ℓ * (K * h)) := by unfold Rad; ring

theorem near_coord {ℓ A : ℝ} {k : ℕ} {v : Zd d} {x : Space d} (h : dist (pt ℓ k v) x ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) (i : Fin d) : |ℓ * 2⁻¹ ^ k * v i - x i| ≤ A * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) :=
  ((coord_le_dist _ _ i).trans h).trans_eq (mul_assoc _ _ _)

theorem half_pow (k : ℕ) : (2⁻¹ : ℝ) ^ (k + 1) = 2⁻¹ ^ k / 2 := by rw [pow_succ]; ring

theorem near_coord_succ {ℓ A : ℝ} (hA0 : 0 ≤ A) {k : ℕ} {w : Zd d} {x : Space d} (h : dist (pt ℓ (k + 1) w) x ≤ A * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * 2⁻¹ ^ (k + 1)) (i : Fin d) : |ℓ * (2⁻¹ ^ k / 2) * w i - x i| ≤ 2 * (A * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k)) := by
  have h0 := near_coord h i
  rw [half_pow] at h0
  refine h0.trans ?_
  have hk := Nat.cast_nonneg (α := ℝ) k
  have h1 : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by push_cast; nlinarith
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ k / 2)) hA0
  linarith

/-- **The link to the next level, one realization.** -/
theorem link_of_clusterBound (hd : 2 ≤ d) {ℓ α A b : ℝ} (hℓ : 0 < ℓ) (hA0 : 0 ≤ A) (hα0 : 0 ≤ α) {a : Zd d} (hα : ∀ i, |(a i : ℝ)| ≤ α) {E O' : Set (Zd d)} {M M' k : ℕ}
    (hch : ∀ z ∈ E, child a z ∈ O' ∧ ∀ w, LAdj (child a z) w → w ∈ O') {x : Space d} (hV : ∀ i, |x i| ≤ b)
    (hM : b + Rad ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k ≤ ℓ * 2⁻¹ ^ k * M) (hM' : b + Rad ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k ≤ ℓ * 2⁻¹ ^ (k + 1) * M')
    (cO' : Lat.ClusterBound (ext O' M') ((k + 1) ^ 2)) {v w : Zd d} (hv : v ∈ mainSites E M) (hw : w ∈ mainSites O' M')
    (hvx : dist (pt ℓ k v) x ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) (hwx : dist (pt ℓ (k + 1) w) x ≤ A * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * 2⁻¹ ^ (k + 1)) :
    ∃ γ, OpenPath O' (child a v) w γ ∧ (γ.length : ℝ) ≤ Lam d ℓ α A * ((k : ℝ) + 1) ^ 4 ∧ ∀ z ∈ γ, dist (pt ℓ (k + 1) z) x ≤ Lam d ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k := by
  have hK : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hh : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hm : (((k + 1) ^ 2 : ℕ) : ℝ) = ((k : ℝ) + 1) ^ 2 := by push_cast; rfl
  have hc : child a v ∈ mainSites O' M' := by
    refine child_main hd hℓ hh hm hch hV (R := Rad ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) ?_ hM cO' hv (near_coord hvx)
    rw [rad_eq]
    have e1 : ℓ * 2⁻¹ ^ k ≤ ℓ * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh.le hK) hℓ.le
    have e3 : 0 ≤ A * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := by positivity
    have e4 : 0 ≤ α * (ℓ * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k)) := by positivity
    linarith
  rw [half_pow] at hM'
  obtain ⟨γ, g1, g2, g3⟩ := link_core hd hℓ hA0 hα0 hh hK hm hα hV (rad_eq ℓ α A _ _) hM' cO' hc hw (near_coord hvx) (near_coord_succ hA0 hwx)
  refine ⟨γ, g1, length_le hℓ hα0 hA0 g2 ?_ hm.le, fun z hz => dist_pt_le hℓ hα0 hA0 fun i => by rw [half_pow]; exact g3 z hz i⟩
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  nlinarith [mul_nonneg hα0 (sub_nonneg.2 hK)]

end ChargeContinuity.B4
