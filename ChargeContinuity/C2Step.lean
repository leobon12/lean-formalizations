import ChargeContinuity.C2Int
import ChargeContinuity.A7Main
import ChargeContinuity.B7Det

/-!
# `StC2`, part 3: cheap steps of a cheap crossing (deterministic)

* `rd e x`: `x` rounded down to the grid of mesh `e`.
* `exists_cheap`: a path of length `≤ 2` which crosses a slab of width `1/8` has in it a piece of displacement `≥ 3·2^{-m}` and length `≤ 3e^{ηm}U(rd x)`, `x` its start, if `Σ U ≥ e^{-ηm}` along all chains (the conclusion of `StB7`(c)).
* `exists_stepData`: the piece is a `StepData` at the rounded start, for some coordinate and sign.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge.Proofs.Mean (Fld)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace ChargeContinuity.C2
open Skel Skel.Sec3
variable {d : ℕ}

/-- rounding down to the grid of mesh `e` -/
def rd (e : ℝ) (x : Space d) : Space d := WithLp.toLp 2 fun k => e * ⌊x k / e⌋

theorem rd_apply (e : ℝ) (x : Space d) (k : Fin d) : rd e x k = e * ⌊x k / e⌋ := rfl

theorem rd_coord {e : ℝ} (he : 0 < e) (x : Space d) (k : Fin d) : |x k - rd e x k| ≤ e := by
  rw [rd_apply]
  have h1 := Int.floor_le (x k / e)
  have h2 := Int.lt_floor_add_one (x k / e)
  rw [le_div_iff₀ he] at h1
  rw [div_lt_iff₀ he] at h2
  rw [abs_le]; constructor <;> nlinarith

theorem norm_le_sum (x : Space d) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

theorem norm_le_of_coord {x : Space d} {e : ℝ} (h : ∀ k, |x k| ≤ e) : ‖x‖ ≤ d * e :=
  (norm_le_sum x).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))

theorem rd_norm {e : ℝ} (he : 0 < e) (x : Space d) : ‖x - rd e x‖ ≤ d * e := norm_le_of_coord fun k => by rw [PiLp.sub_apply]; exact rd_coord he x k

/-- one coordinate carries the share `1/d` of the norm, with a sign -/
theorem exists_coord (hd : 0 < d) (x : Space d) : ∃ (j : Fin d) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ ‖x‖ / d ≤ σ * x j := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have h1 : ‖x‖ ≤ d * |x j| := norm_le_of_coord fun k => hj k (Finset.mem_univ k)
  have h2 : ‖x‖ / d ≤ |x j| := by rw [div_le_iff₀ (Nat.cast_pos.2 hd)]; linarith
  rcases le_total 0 (x j) with h | h
  · exact ⟨j, 1, Or.inl rfl, by rwa [one_mul, ← abs_of_nonneg h]⟩
  · exact ⟨j, -1, Or.inr rfl, by rwa [neg_one_mul, ← abs_of_nonpos h]⟩

/-- **a cheap piece in a slab** -/
theorem exists_cheap {D : ExtMetric (Space d)} (hd : 0 < d) {P : ℝ → Space d} {u v : ℝ} (huv : u ≤ v) (hP : ContinuousOn P (Icc u v)) (hL : D.len P u v ≤ 2) (hbox : ∀ s ∈ Icc u v, P s ∈ cbox (0 : Space d) 2)
    {j : Fin d} {σ lo hi : ℝ} (hσ : σ = 1 ∨ σ = -1) (hlh : lo + 1 / 8 ≤ hi) (hu : σ * P u j ≤ lo) (hv : hi ≤ σ * P v j) {m : ℕ} (hm : msh m ≤ 1 / 1000) {η : ℝ} {U : Space d → ℝ} (hU : ∀ x, 0 < U x)
    (hch : ∀ (N : ℕ) (z : ℕ → Space d), (∀ i ≤ N, ‖z i‖ ≤ 2 * d + 1) → (∀ i < N, ‖z (i + 1) - z i‖ ≤ 4 * msh m) → 1 / 16 ≤ ‖z 0 - z N‖ → Real.exp (-η * m) ≤ ∑ i ∈ Finset.range (N + 1), U (z i)) :
    ∃ a c, u ≤ a ∧ a ≤ c ∧ c ≤ v ∧ lo ≤ σ * P a j ∧ σ * P a j ≤ hi ∧ 3 * msh m ≤ ‖P c - P a‖ ∧ D.len P a c ≤ ENNReal.ofReal (3 * Real.exp (η * m) * U (rd (msh m / (100 * d)) (P a))) := by
  have hr := msh_pos m
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set e := msh m / (100 * d) with he
  have he0 : 0 < e := by positivity
  have hde : d * e = msh m / 100 := by rw [he]; field_simp
  have hg : Continuous fun x : Space d => σ * x j := continuous_const.mul (EuclideanSpace.proj j : Space d →L[ℝ] ℝ).continuous
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6, -⟩ := A7.exists_arm (f := fun x : Space d => σ * x j) hg hP huv (by linarith : lo < hi) hu hv
  have hlev : ∀ a ∈ Icc s t, lo ≤ σ * P a j ∧ σ * P a j ≤ hi := fun a ha => by
    rcases ha.1.eq_or_lt with rfl | ha1
    · exact ⟨h4.ge, by linarith⟩
    rcases ha.2.eq_or_lt with rfl | ha2
    · exact ⟨by linarith, h5.le⟩
    · exact ⟨(h6 a ⟨ha1, ha2⟩).1.le, (h6 a ⟨ha1, ha2⟩).2.le⟩
  have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc h1 h3
  by_contra hcon
  push Not at hcon
  have key : ∀ a ∈ Icc s t, ∀ c ∈ Icc a t, 3 * msh m ≤ ‖P c - P a‖ → ENNReal.ofReal (3 * Real.exp (η * m) * U (rd e (P a))) ≤ D.len P a c := fun a ha c hc hac =>
    (hcon a c (h1.trans ha.1) hc.1 (hc.2.trans h3) (hlev a ha).1 (hlev a ha).2 hac).le
  obtain ⟨N, z, hz0, hzm, hzs, hzN, hzl⟩ := B7.exists_stops D P (fun x => ENNReal.ofReal (3 * Real.exp (η * m) * U (rd e x))) (δ := 3 * msh m) (by positivity) h2.le (hP.mono hsub) key
  have hst : 1 / 8 ≤ ‖P s - P t‖ := by
    have h7 := abs_coord_le (P s - P t) j
    have h8 : |σ * (P s j - P t j)| = |P s j - P t j| := by rcases hσ with h | h <;> simp [h, abs_sub_comm]
    rw [PiLp.sub_apply, ← h8, mul_sub, h4, h5, abs_sub_comm] at h7
    linarith [le_abs_self (hi - lo)]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0, hz0, norm_sub_rev] at hzN; linarith
  have hrd : ∀ x : Space d, ‖x - rd e x‖ ≤ msh m / 100 := fun x => (rd_norm he0 x).trans hde.le
  have h9 := hch n (fun i => rd e (z i)) (fun i _ => ?_) (fun i hi => ?_) ?_
  · have h10 : (3 : ℝ) ≤ 3 * Real.exp (η * m) * ∑ i ∈ Finset.range (n + 1), U (rd e (z i)) := by
      have := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 3 * Real.exp (η * m))
      rwa [mul_assoc 3 (Real.exp _) (Real.exp _), ← Real.exp_add, show η * m + -η * m = 0 by ring, Real.exp_zero, mul_one] at this
    have h11 : ENNReal.ofReal 3 ≤ 2 := by
      refine (ENNReal.ofReal_le_ofReal h10).trans (le_trans ?_ (hzl.trans ((eVariationOn.mono _ hsub).trans hL)))
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hU (rd e (z i)); positivity]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h11
    norm_num at h11
  · obtain ⟨s', hs', hs''⟩ := hzm i
    have h10 : ‖z i‖ ≤ d * 2 := norm_le_of_coord fun k => by rw [← hs'']; simpa using hbox s' (hsub hs') k
    have h11 : rd e (z i) = z i - (z i - rd e (z i)) := by abel
    rw [h11]; linarith [norm_sub_le (z i) (z i - rd e (z i)), hrd (z i)]
  · have h10 : rd e (z (i + 1)) - rd e (z i) = (z (i + 1) - z i) - (z (i + 1) - rd e (z (i + 1))) + (z i - rd e (z i)) := by abel
    rw [h10]
    linarith [norm_add_le ((z (i + 1) - z i) - (z (i + 1) - rd e (z (i + 1)))) (z i - rd e (z i)), norm_sub_le (z (i + 1) - z i) (z (i + 1) - rd e (z (i + 1))), hrd (z i), hrd (z (i + 1)), hzs i (by omega)]
  · have h10 : P s - P t = (rd e (z 0) - rd e (z n)) + (z 0 - rd e (z 0)) - (z n - rd e (z n)) - (z (n + 1) - z n) - (P t - z (n + 1)) := by rw [hz0]; abel
    rw [h10] at hst
    have a1 := norm_sub_le ((rd e (z 0) - rd e (z n)) + (z 0 - rd e (z 0)) - (z n - rd e (z n)) - (z (n + 1) - z n)) (P t - z (n + 1))
    have a2 := norm_sub_le ((rd e (z 0) - rd e (z n)) + (z 0 - rd e (z 0)) - (z n - rd e (z n))) (z (n + 1) - z n)
    have a3 := norm_sub_le ((rd e (z 0) - rd e (z n)) + (z 0 - rd e (z 0))) (z n - rd e (z n))
    have a4 := norm_add_le (rd e (z 0) - rd e (z n)) (z 0 - rd e (z 0))
    linarith [hrd (z 0), hrd (z n), hzs n (by omega)]

/-- **the cheap piece as a `StepData`** -/
theorem exists_stepData {D : ExtMetric (Space d)} (hd : 0 < d) {f : Fld d} {χ t η : ℝ} {m : ℕ} {P : ℝ → Space d} {a c : ℝ} (hP : IsPath D P a c) (hc : ContinuousOn P (Icc a c)) (hfar : 3 * msh m ≤ ‖P c - P a‖)
    (hL : D.len P a c ≤ ENNReal.ofReal (3 * Real.exp (η * m) * un χ t f m (rd (msh m / (100 * d)) (P a))))
    (hex : ∀ l : ℕ, ∀ s ∈ Icc a c, ∀ s' ∈ Icc s c, msh (m + l) ≤ ‖P s' - P s‖ → ENNReal.ofReal (Real.exp (-η * ↑(m + l)) * un χ t f (m + l) (P s)) ≤ D.len P s s') :
    ∃ (j : Fin d) (σ b : ℝ), StepData D f χ t η m (rd (msh m / (100 * d)) (P a)) j σ P a b c := by
  have hr := msh_pos m
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨b, hb, h1, h2⟩ := A7.exists_first_level (f := fun x : Space d => ‖x - P a‖) (q := msh m) (by fun_prop) hc (by simp [hr.le]) ⟨c, right_mem_Icc.2 hP.curve.1, by linarith⟩
  obtain ⟨j, σ, hσ, h3⟩ := exists_coord hd (P b - P a)
  refine ⟨j, σ, b, ⟨hP, hc, hb, fun s hs => ?_, hfar, hσ, by rw [← h1]; exact h3, fun k => rd_coord (by positivity) _ k, hL, hex⟩⟩
  rcases hs.2.eq_or_lt with rfl | h4
  · exact h1.le
  · exact (h2 s ⟨hs.1, h4⟩).le

end ChargeContinuity.C2
