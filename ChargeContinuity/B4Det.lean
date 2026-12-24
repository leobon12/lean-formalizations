import ChargeContinuity.B4Link

/-!
# `StB4`, part 3: routes around bad clusters, one realization

`routed_of_clusterBound`: `Routed` follows if the bad `∗`-clusters of three labelings are small and the boxes are large enough.
-/

set_option autoImplicit false

open Relation HigherDimLFPP.Perc StrongConfluence
open PositiveQMetric (Space)

namespace ChargeContinuity.B4

variable {d : ℕ}

/-- a main site near every point -/
theorem exists_main (hd : 2 ≤ d) {ℓ h : ℝ} (hs : 0 < ℓ * h) {E : Set (Zd d)} {M m : ℕ} (cE : Lat.ClusterBound (ext E M) m) (x : Fin d → ℝ) : ∃ v ∈ mainSites E M, ∀ i, |ℓ * h * v i - x i| ≤ ℓ * h * (m + 1) := by
  obtain ⟨t, ht, hmem⟩ := Lat.exists_ray_infComp hd (ext_fin E M) cE (fun i => round (x i / (ℓ * h))) ⟨0, by omega⟩
  refine ⟨_, hmem, fun i => ?_⟩
  set z₀ : Zd d := fun i => round (x i / (ℓ * h)) with hz₀
  set z : Zd d := z₀ + Pi.single ⟨0, by omega⟩ (t : ℤ) with hz
  have h1 : |(z i : ℝ) - z₀ i| ≤ m := by
    have : |z i - z₀ i| ≤ (m : ℤ) := by
      rw [hz, Pi.add_apply, add_sub_cancel_left]
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; rw [Pi.single_eq_same, Nat.abs_cast]; exact_mod_cast ht
      · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
    exact_mod_cast this
  have h2 : |(z₀ i : ℝ) - x i / (ℓ * h)| ≤ 1 := by rw [abs_sub_comm]; linarith [abs_sub_round (x i / (ℓ * h))]
  have h4 : ℓ * h * z i - x i = ℓ * h * ((z i : ℝ) - x i / (ℓ * h)) := by rw [mul_sub, mul_div_cancel₀ _ hs.ne']
  rw [h4, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_le (z i : ℝ) (z₀ i) (x i / (ℓ * h))]) hs.le

theorem join_core (hd : 2 ≤ d) {ℓ α A b h K R : ℝ} (hℓ : 0 < ℓ) (hA0 : 0 ≤ A) (hα0 : 0 ≤ α) (hh : 0 < h) (hK : 1 ≤ K) {m : ℕ} (hm : (m : ℝ) + 1 ≤ K) {O : Set (Zd d)} {M : ℕ}
    {x : Fin d → ℝ} (hV : ∀ i, |x i| ≤ b) (hR : R = 4 * (A * (K * h)) + α * (ℓ * (K * h)) + 2 * (ℓ * (K * h))) (hM : b + R ≤ ℓ * h * M) (cO : Lat.ClusterBound (ext O M) m) {v w : Zd d} (hv : v ∈ mainSites O M) (hw : w ∈ mainSites O M)
    (hvx : ∀ i, |ℓ * h * v i - x i| ≤ A * (K * h)) (hwx : ∀ i, |ℓ * h * w i - x i| ≤ 2 * (A * (K * h))) :
    ∃ γ, OpenPath O v w γ ∧ γ.length ≤ 3 ^ d * (d * ⌈3 * A / ℓ * K⌉₊ + 1) * (m + 1) ∧ ∀ z ∈ γ, ∀ i, |ℓ * h * z i - x i| ≤ R := by
  have hs : 0 < ℓ * h := by positivity
  have e2 : 0 ≤ ℓ * (K * h) := by positivity
  have e4 : 0 ≤ α * (ℓ * (K * h)) := by positivity
  have hn2 : ℓ * h * (3 * A / ℓ * K) = 3 * (A * (K * h)) := by field_simp
  have hvw : ∀ i, |(v i : ℝ) - w i| ≤ ⌈3 * A / ℓ * K⌉₊ := fun i => by
    refine le_trans (le_of_mul_le_mul_left ?_ hs) (Nat.le_ceil _)
    have h1 := hvx i
    have h2 := hwx i
    have h3 : ℓ * h * |(v i : ℝ) - w i| = |ℓ * h * (v i : ℝ) - ℓ * h * w i| := by rw [← mul_sub, abs_mul, abs_of_pos hs]
    rw [h3, hn2]
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hn : (⌈3 * A / ℓ * K⌉₊ : ℝ) ≤ 3 * A / ℓ * K + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine exists_route hd cO hv hw hs hvx hvw ?_ fun i => by linarith [hV i]
  have h5 : ℓ * h * ((⌈3 * A / ℓ * K⌉₊ : ℝ) + (m : ℝ)) ≤ ℓ * h * (3 * A / ℓ * K + K) := mul_le_mul_of_nonneg_left (by linarith) hs.le
  have h6 : ℓ * h * (3 * A / ℓ * K + K) = 3 * (A * (K * h)) + ℓ * (K * h) := by rw [mul_add, hn2]; ring
  linarith

/-- **Two main sites of one level, one realization.** -/
theorem join_of_clusterBound (hd : 2 ≤ d) {ℓ α A b : ℝ} (hℓ : 0 < ℓ) (hA0 : 0 ≤ A) (hα0 : 0 ≤ α) {O : Set (Zd d)} {M k : ℕ} {x y : Space d} (hV : ∀ i, |x i| ≤ b)
    (hM : b + Rad ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k ≤ ℓ * 2⁻¹ ^ k * M) (cO : Lat.ClusterBound (ext O M) (k ^ 2)) (hxy : dist x y ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) {v w : Zd d} (hv : v ∈ mainSites O M) (hw : w ∈ mainSites O M)
    (hvx : dist (pt ℓ k v) x ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) (hwy : dist (pt ℓ k w) y ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) :
    ∃ γ, OpenPath O v w γ ∧ (γ.length : ℝ) ≤ Lam d ℓ α A * ((k : ℝ) + 1) ^ 4 ∧ ∀ z ∈ γ, dist (pt ℓ k z) x ≤ Lam d ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hK : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hh : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hm : ((k ^ 2 : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by push_cast; nlinarith
  have hwx : ∀ i, |ℓ * 2⁻¹ ^ k * w i - x i| ≤ 2 * (A * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k)) := fun i => by
    have h1 := near_coord hwy i
    have h2 : |y i - x i| ≤ A * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := ((abs_sub_comm _ _).trans_le ((coord_le_dist x y i).trans hxy)).trans_eq (mul_assoc _ _ _)
    linarith [abs_sub_le (ℓ * 2⁻¹ ^ k * w i) (y i) (x i)]
  obtain ⟨γ, g1, g2, g3⟩ := join_core hd hℓ hA0 hα0 hh hK hm hV (rad_eq ℓ α A _ _) hM cO hv hw (near_coord hvx) hwx
  refine ⟨γ, g1, length_le hℓ hα0 hA0 g2 ?_ (by linarith), fun z hz => dist_pt_le hℓ hα0 hA0 (g3 z hz)⟩
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have h6 : 3 * A / ℓ * ((k : ℝ) + 1) ^ 2 ≤ 6 * A / ℓ * ((k : ℝ) + 1) ^ 2 := by gcongr; norm_num
  nlinarith [mul_nonneg hα0 (zero_le_one.trans hK)]

/-- **`StB4`, one realization.** -/
theorem routed_of_clusterBound (hd : 2 ≤ d) {ℓ α A b : ℝ} (hℓ : 0 < ℓ) (hA : d * ℓ ≤ A) {a : Zd d} (hα : ∀ i, |(a i : ℝ)| ≤ α) {O E : ℕ → Set (Zd d)} {M : ℕ → ℕ} {V : Set (Space d)} {k : ℕ} (hEO : ∀ j, E j ⊆ O j)
    (hch : ∀ z ∈ E k, child a z ∈ O (k + 1) ∧ ∀ w, LAdj (child a z) w → w ∈ O (k + 1)) (hV : ∀ x ∈ V, ∀ i, |x i| ≤ b)
    (hM : b + Rad ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k ≤ ℓ * 2⁻¹ ^ k * M k) (hM' : b + Rad ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k ≤ ℓ * 2⁻¹ ^ (k + 1) * M (k + 1))
    (cE : Lat.ClusterBound (ext (E k) (M k)) (k ^ 2)) (cO : Lat.ClusterBound (ext (O k) (M k)) (k ^ 2)) (cO' : Lat.ClusterBound (ext (O (k + 1)) (M (k + 1))) ((k + 1) ^ 2)) :
    Routed ℓ a O E (fun j => mainSites (E j) (M j)) V A (Lam d ℓ α A) k := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hα0 : 0 ≤ α := (abs_nonneg _).trans (hα ⟨0, by omega⟩)
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hh : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hs : 0 < ℓ * 2⁻¹ ^ k := by positivity
  have hEOm : ∀ j, mainSites (E j) (M j) ⊆ mainSites (O j) (M j) := fun j => Lat.infComp_mono (ext_mono (hEO j) _)
  refine ⟨fun x => ?_, fun x hx v hv hvx => ?_, fun x hx y hxy v hv w hw hvx hwy => join_of_clusterBound hd hℓ hA0 hα0 (hV x hx) hM cO hxy (hEOm k hv) (hEOm k hw) hvx hwy,
    fun x hx v hv w hw hvx hwx => link_of_clusterBound hd hℓ hA0 hα0 hα hch (hV x hx) hM hM' cO' hv (hEOm (k + 1) hw) hvx hwx⟩
  · obtain ⟨v, hv, h⟩ := exists_main hd hs cE (fun i => x i)
    refine ⟨v, hv, (dist_le_of_coord (by positivity) h).trans ?_⟩
    have h1 : ((k ^ 2 : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by push_cast; nlinarith
    calc (d : ℝ) * (ℓ * 2⁻¹ ^ k * (((k ^ 2 : ℕ) : ℝ) + 1)) ≤ d * (ℓ * 2⁻¹ ^ k * ((k : ℝ) + 1) ^ 2) := by gcongr
      _ = d * ℓ * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := by ring
      _ ≤ A * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k := (mul_assoc _ _ _).symm
  · refine of_near hs (hV x hx) hM (fun i => (near_coord hvx i).trans ?_) hv.1
    rw [rad_eq]
    have e2 : 0 ≤ ℓ * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := by positivity
    have e3 : 0 ≤ A * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := by positivity
    have e4 : 0 ≤ α * (ℓ * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k)) := by positivity
    linarith

end ChargeContinuity.B4
