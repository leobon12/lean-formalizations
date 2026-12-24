import ThickPoints.SkelRT4

/-! # Step P7a: topology of a set which can be reached from everywhere

`exists_ray` (infinite concatenation) is proved here directly, by a telescoping sum; step P2b is not needed. -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Ph

open RT4

variable {d : ℕ}

/-- The open part of the curve is in `T`. -/
abbrev Inner (T : Set (Space d)) (Q : Curve d) : Prop := ∀ t ∈ Ioo (0 : I) 1, Q t ∈ T

/-- P7a(1): an approximable property is found on a curve inside a given connected open set. -/
theorem exists_curve_in {G : Curve d → Prop} (hG : Approx G) {U : Set (Space d)} (hU : IsOpen U) (hc : IsConnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) : ∃ Q : Curve d, Q 0 = x ∧ Q 1 = y ∧ (∀ t, Q t ∈ U) ∧ G Q := by
  obtain ⟨γ, hγ⟩ := (hU.isConnected_iff_isPathConnected.1 hc).joinedIn x hx y hy
  obtain ⟨δ, hδ, hs⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open hU (range_subset_iff.2 hγ)
  obtain ⟨Q, h0, h1, hd, hQ⟩ := hG γ.toContinuousMap δ hδ
  refine ⟨Q, by simpa using h0, by simpa using h1, fun t => hs ?_, hQ⟩
  exact Metric.mem_thickening_iff.2 ⟨γ t, mem_range_self t, by rw [dist_eq_norm]; exact hd t⟩

/-- Two points of `S ⊇ T` in a connected open `U` are joined in `S ∩ U`. -/
theorem joinedIn_inter {T S : Set (Space d)} (hT : Approx (Inner T)) (hTS : T ⊆ S) {U : Set (Space d)} (hU : IsOpen U)
    (hc : IsConnected U) {x y : Space d} (hx : x ∈ S ∩ U) (hy : y ∈ S ∩ U) : JoinedIn (S ∩ U) x y := by
  obtain ⟨Q, h0, h1, hQU, hQ⟩ := exists_curve_in hT hU hc hx.2 hy.2
  refine ⟨⟨Q, h0, h1⟩, fun t => ⟨?_, hQU t⟩⟩
  change Q t ∈ S
  rcases eq_or_ne t 0 with rfl | h
  · rw [h0]; exact hx.1
  rcases eq_or_ne t 1 with rfl | h'
  · rw [h1]; exact hy.1
  exact hTS (hQ t ⟨unitInterval.pos_iff_ne_zero.2 h, unitInterval.lt_one_iff_ne_one.2 h'⟩)

theorem dense_of_approx {T : Set (Space d)} (hT : Approx (Inner T)) : Dense T := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  obtain ⟨Q, -, -, hd, hQ⟩ := hT (ContinuousMap.const I x) r hr
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨Q m, by rw [Metric.mem_ball, dist_eq_norm]; exact hd m,
    hQ m ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩⟩

theorem isConnected_ball (x : Space d) {r : ℝ} (hr : 0 < r) : IsConnected (Metric.ball x r) :=
  (convex_ball x r).isConnected (Metric.nonempty_ball.2 hr)

theorem isPathConnected_of_approx {T S : Set (Space d)} (hT : Approx (Inner T)) (hTS : T ⊆ S) : IsPathConnected S := by
  refine isPathConnected_iff.2 ⟨(dense_of_approx hT).nonempty.mono hTS, fun x hx y hy => ?_⟩
  have := joinedIn_inter hT hTS isOpen_univ isConnected_univ (x := x) (y := y) ⟨hx, trivial⟩ ⟨hy, trivial⟩
  exact this.mono inter_subset_left

theorem locallyPathConnected_of_approx {T S : Set (Space d)} (hT : Approx (Inner T)) (hTS : T ⊆ S) :
    LocallyPathConnectedSpace S := by
  refine LocallyPathConnectedSpace.of_bases (fun x : S => Metric.nhds_basis_ball) fun x r hr => ?_
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, isPathConnected_iff]
  have himg : (Subtype.val '' Metric.ball x r : Set (Space d)) = S ∩ Metric.ball x.1 r := by
    ext z; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨z, h1⟩, h2, rfl⟩
  rw [himg]
  exact ⟨⟨x, x.2, Metric.mem_ball_self hr⟩, fun y hy z hz =>
    joinedIn_inter hT hTS Metric.isOpen_ball (isConnected_ball _ hr) hy hz⟩

/-- Infinite concatenation: `R` runs through the path `β n` during `[n, n+1]`. -/
theorem exists_ray (z : ℕ → Space d) (β : ∀ n, Path (z n) (z (n + 1))) :
    ∃ R : C(ℝ≥0, Space d), R 0 = z 0 ∧ ∀ t, R t ∈ range (β ⌊t⌋₊) := by
  let f : ℕ → ℝ≥0 → Space d := fun n t => (β n).extend ((t : ℝ) - n) - z n
  have hf : ∀ n, Continuous (f n) := fun n =>
    ((β n).continuous_extend.comp (NNReal.continuous_coe.sub continuous_const)).sub continuous_const
  have hz : ∀ (n : ℕ) (t : ℝ≥0), t ≤ n → f n t = 0 := fun n t h => by
    have : (t : ℝ) - n ≤ 0 := sub_nonpos.2 (by exact_mod_cast h)
    simp only [f, (β n).extend_of_le_zero this, sub_self]
  have h1 : ∀ (n : ℕ) (t : ℝ≥0), (n : ℝ≥0) + 1 ≤ t → f n t = z (n + 1) - z n := fun n t h => by
    have h' : (n : ℝ) + 1 ≤ t := by exact_mod_cast h
    simp only [f, (β n).extend_of_one_le (by linarith : (1 : ℝ) ≤ (t : ℝ) - n)]
  let R : ℝ≥0 → Space d := fun t => z 0 + ∑ n ∈ Finset.range (⌊t⌋₊ + 1), f n t
  have hR : ∀ (N : ℕ) (t : ℝ≥0), t < N → R t = z 0 + ∑ n ∈ Finset.range N, f n t := fun N t h => by
    have hN : ⌊t⌋₊ + 1 ≤ N := Nat.succ_le_of_lt ((Nat.floor_lt zero_le).2 h)
    simp only [R]
    rw [Finset.sum_subset (Finset.range_mono hN) fun n _ hn => hz n t ?_]
    rw [Finset.mem_range, not_lt] at hn
    exact (Nat.lt_floor_add_one t).le.trans (by exact_mod_cast hn)
  have hcont : Continuous R := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have : Continuous fun t => z 0 + ∑ n ∈ Finset.range N, f n t :=
      continuous_const.add (continuous_finsetSum _ fun n _ => hf n)
    refine this.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hN] with s hs using (hR N s hs).symm
  have hval : ∀ t, R t = (β ⌊t⌋₊).extend ((t : ℝ) - ⌊t⌋₊) := fun t => by
    have : ∑ n ∈ Finset.range ⌊t⌋₊, f n t = z ⌊t⌋₊ - z 0 := by
      rw [← Finset.sum_range_sub z]
      refine Finset.sum_congr rfl fun n hn => h1 n t ?_
      have : ((n + 1 : ℕ) : ℝ≥0) ≤ ⌊t⌋₊ := by exact_mod_cast Finset.mem_range.1 hn
      exact (by simpa using this : (n : ℝ≥0) + 1 ≤ ⌊t⌋₊).trans (Nat.floor_le zero_le)
    simp only [R, Finset.sum_range_succ, this, f]
    abel
  refine ⟨⟨R, hcont⟩, ?_, fun t => ?_⟩
  · change R 0 = z 0
    rw [hval]; simp
  · change R t ∈ _
    rw [hval]; exact ⟨projIcc 0 1 zero_le_one _, rfl⟩

/-- From every point of `S ⊇ T` there is a proper path to infinity in `S`. -/
theorem exists_path_to_infinity (hd : 1 ≤ d) {T S : Set (Space d)} (hT : Approx (Inner T)) (hTS : T ⊆ S) {x : Space d}
    (hx : x ∈ S) : ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ S) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop := by
  let v : Space d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  let c : ℕ → Space d := fun j => (3 * j : ℝ) • v
  have hcn : ∀ j, ‖c j‖ = 3 * j := fun j => by
    simp only [c, norm_smul, hv, mul_one, Real.norm_eq_abs]; exact abs_of_nonneg (by positivity)
  have hcs : ∀ j, dist (c (j + 1)) (c j) = 3 := fun j => by
    rw [dist_eq_norm]; simp only [c]; rw [← sub_smul, norm_smul, hv]; push_cast; norm_num [mul_add]
  have hw : ∀ j, ∃ w ∈ T, dist w (c j) < 1 / 4 := fun j => by
    obtain ⟨w, h1, h2⟩ := (dense_of_approx hT).exists_mem_open Metric.isOpen_ball
      (Metric.nonempty_ball.2 (by norm_num : (0 : ℝ) < 1 / 4) : (Metric.ball (c j) (1 / 4)).Nonempty)
    exact ⟨w, h1, h2⟩
  choose w hwT hwd using hw
  let z : ℕ → Space d := fun j => if j = 0 then x else w j
  have hzS : ∀ j, z j ∈ S := fun j => by
    by_cases h : j = 0 <;> simp only [z, h, ite_true, ite_false]
    exacts [hx, hTS (hwT j)]
  have hj : ∀ j, ∃ β : Path (z j) (z (j + 1)), ∀ t, β t ∈ S ∧ (j ≠ 0 → dist (β t) (c j) < 4) := fun j => by
    rcases eq_or_ne j 0 with rfl | h
    · obtain ⟨β, hβ⟩ := (isPathConnected_of_approx hT hTS).joinedIn _ (hzS 0) _ (hzS 1)
      exact ⟨β, fun t => ⟨hβ t, fun h => absurd rfl h⟩⟩
    · obtain ⟨β, hβ⟩ := joinedIn_inter hT hTS (Metric.isOpen_ball (x := c j) (ε := 4)) (isConnected_ball _ (by norm_num))
        (x := z j) (y := z (j + 1)) ⟨hzS j, by
          simp only [z, h, ite_false, Metric.mem_ball]; linarith [hwd j]⟩ ⟨hzS _, by
          simp only [z, Nat.succ_ne_zero, ite_false, Metric.mem_ball]
          linarith [hwd (j + 1), hcs j, dist_triangle (w (j + 1)) (c (j + 1)) (c j)]⟩
      exact ⟨β, fun t => ⟨(hβ t).1, fun _ => (hβ t).2⟩⟩
  choose β hβS hβd using fun j => (hj j).imp fun β h => (⟨fun t => (h t).1, fun t => (h t).2⟩ :
    (∀ t, β t ∈ S) ∧ ∀ t, j ≠ 0 → dist (β t) (c j) < 4)
  obtain ⟨R, h0, hR⟩ := exists_ray z β
  refine ⟨R, by rw [h0]; simp [z], fun t => ?_, tendsto_atTop.2 fun b => ?_⟩
  · obtain ⟨s, hs⟩ := hR t; rw [← hs]; exact hβS _ s
  · obtain ⟨N, hN⟩ := exists_nat_gt (b + 4)
    filter_upwards [eventually_ge_atTop ((N + 1 : ℕ) : ℝ≥0)] with t ht
    have hfl : N + 1 ≤ ⌊t⌋₊ := Nat.le_floor ht
    obtain ⟨s, hs⟩ := hR t
    have h1 := hβd ⌊t⌋₊ s (by omega)
    rw [hs, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (c ⌊t⌋₊) (R t)
    rw [norm_sub_rev, hcn] at h2
    have h3 : (N : ℝ) + 1 ≤ ⌊t⌋₊ := by exact_mod_cast hfl
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith

/-- **Step P7a.** -/
theorem main_P7a : StP7a := by
  intro d hd
  refine ⟨fun G hG U hU hc x hx y hy => exists_curve_in hG hU hc hx hy, fun T hT => ⟨dense_of_approx hT, fun S hTS =>
    ⟨locallyPathConnected_of_approx hT hTS, isPathConnected_of_approx hT hTS, fun x hx => exists_path_to_infinity hd hT hTS hx⟩⟩⟩

end ThickPoints.Ph
