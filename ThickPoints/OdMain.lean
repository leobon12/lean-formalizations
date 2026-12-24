import ThickPoints.OdDefs
import ThickPoints.SkelRT4
import HigherDimLQGMetric.DGZ.FKG

/-!
# E6 and E6b: `GoodBands` for almost every outcome

The routes of E3b for `ξ_m → ∞` with `-charge K ξ_m ≥ a - 1/(3(m+1))` have the error `3 n/(3(m+1))`; the constants `C, q` do not depend on `ξ`, so E4 gives one error `o(n)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped unitInterval

namespace ThickPoints.Od

open RT3 (disp Osc Tube RoutesAt GoodBands SlopeBelow)

variable {d : ℕ}

/-- The routes at one `n`, with error `ε`, for the map `p`. -/
def Routes (H : ℕ → Space d → ℝ) (a R C : ℝ) (q n : ℕ) (ε : ℝ) (p : Space d → Space d) : Prop :=
  ∀ x, ‖x‖ ≤ R → ‖p x - x‖ ≤ disp C q n ∧
    (∀ y, ‖y‖ ≤ R → ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → JoinedIn (Tube H a ε C q (2 * n) n x) (p x) (p y)) ∧
    JoinedIn (⋃ k ∈ Icc n (2 * n), Tube H a ε C q (2 * n) k x) x (p x)

/-- A tube for the slope `b ≥ a - η` and the error `err` is in the tube for the slope `a` and the error `err + η n`. -/
theorem tube_subset (H : ℕ → Space d → ℝ) {a b η err err' C : ℝ} {q n k : ℕ} (x : Space d) (hη : 0 ≤ η) (hb : a - η ≤ b) (he : err + η * n ≤ err')
    (hk : k ∈ Icc n (2 * n)) : Tube H b err C q (2 * n) k x ⊆ Tube H a err' C q (2 * n) k x := by
  rintro z ⟨h1, h2⟩
  refine ⟨h1, fun j hj => le_trans ?_ (h2 j hj)⟩
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hjk : (0 : ℝ) ≤ j - k := sub_nonneg.2 (Nat.cast_le.2 hj.1)
  have hjn : (j : ℝ) - k ≤ n := by
    have h3 : (j : ℝ) ≤ 2 * n := by exact_mod_cast hj.2
    have h4 : (n : ℝ) ≤ k := Nat.cast_le.2 hk.1
    linarith
  have h5 : ((j : ℝ) - k) * Real.log 2 ≤ n := (mul_le_of_le_one_right hjk hl).trans hjn
  have h6 := mul_le_mul_of_nonneg_right hb (mul_nonneg hjk hl0.le)
  have h7 := mul_le_mul_of_nonneg_left h5 hη
  linarith

theorem Routes.weaken {H : ℕ → Space d → ℝ} {a b η err err' R C : ℝ} {q n : ℕ} {p : Space d → Space d} (h : Routes H b R C q n err p)
    (hη : 0 ≤ η) (hb : a - η ≤ b) (he : err + η * n ≤ err') : Routes H a R C q n err' p := fun x hx =>
  ⟨(h x hx).1, fun y hy hxy => ((h x hx).2.1 y hy hxy).mono (tube_subset H x hη hb he ⟨le_rfl, by omega⟩),
    (h x hx).2.2.mono (iUnion₂_mono fun _ hk => tube_subset H x hη hb he hk)⟩

/-- `RoutesAt` from the routes at each large `n`. -/
theorem exists_routesAt {H : ℕ → Space d → ℝ} {a R C : ℝ} {q : ℕ}
    (h : ∃ e, RT3.Small e ∧ ∀ᶠ n in atTop, ∃ p, Routes H a R C q n (e n) p) : ∃ e p n₀, RoutesAt H a R C q e p n₀ := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨n₀, h⟩ := eventually_atTop.1 h
  choose! p hp using h
  refine ⟨e, p, n₀, he, fun n hn x hx => ⟨(hp n hn x hx).1, fun y hy hxy => ?_, ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := (hp n hn x hx).2.1 y hy hxy
    exact ⟨γ, hγ⟩
  · obtain ⟨γ, hγ⟩ := (hp n hn x hx).2.2
    refine ⟨γ, fun t => ?_⟩
    obtain ⟨k, hk, h1⟩ := mem_iUnion₂.1 (hγ t)
    exact ⟨k, hk, h1⟩

/-- E6 from E3b. -/
theorem main_E6_of (h : RT3.StE3b) : RT3.StE6 := by
  intro d _ K a hd hSL Ω _ P S
  obtain ⟨C, q, h⟩ := h hd
  have hη : ∀ m : ℕ, (0 : ℝ) < 1 / (3 * ((m : ℝ) + 1)) := fun m => by positivity
  choose ξ hξ hq ha using fun m : ℕ => hSL _ (hη m)
  have hξ0 : ∀ m, 0 < ξ m := fun m => (one_div_pos.2 (hη m)).trans_le (hξ m)
  have h1 : ∀ᵐ ω ∂P, ∀ R m : ℕ, ∀ᶠ n : ℕ in atTop, ∃ p, Routes (fun n x => -S.H 0 n x ω) (-charge K (ξ m)) R C q n (2 * n / ξ m) p :=
    ae_all_iff.2 fun R => ae_all_iff.2 fun m => h K (hξ0 m) (hq m) R S
  filter_upwards [h1, main_E5 K S] with ω h1 h2
  refine ⟨fun n => (S.continuous_H n.cast_nonneg ω).neg, h2, fun R => ?_⟩
  obtain ⟨R', hR⟩ := exists_nat_ge R
  refine ⟨C, q, exists_routesAt (exists_small (fun n ε => ∃ p, Routes _ a R C q n ε p) fun m => ?_)⟩
  filter_upwards [h1 R' m] with n hn
  obtain ⟨p, hp⟩ := hn
  have hp' : Routes (fun n x => -S.H 0 n x ω) (-charge K (ξ m)) R C q n (2 * n / ξ m) p := fun x hx =>
    ⟨(hp x (hx.trans hR)).1, fun y hy hxy => (hp x (hx.trans hR)).2.1 y (hy.trans hR) hxy, (hp x (hx.trans hR)).2.2⟩
  refine ⟨p, hp'.weaken (hη m).le (ha m) ?_⟩
  have h3 : 1 / ξ m ≤ 1 / (3 * ((m : ℝ) + 1)) := (one_div_le (hξ0 m) (hη m)).2 (hξ m)
  calc 2 * (n : ℝ) / ξ m + 1 / (3 * ((m : ℝ) + 1)) * n = 2 * n * (1 / ξ m) + 1 / (3 * ((m : ℝ) + 1)) * n := by ring
    _ ≤ 2 * n * (1 / (3 * ((m : ℝ) + 1))) + 1 / (3 * ((m : ℝ) + 1)) * n := by gcongr
    _ = n / ((m : ℝ) + 1) := by field_simp; ring

/-- Every band sequence is almost surely `-S.H 0 n` for a setup `S` over `-W`. -/
theorem exists_setup_neg [NeZero d] (K : NoiseKernel d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K.1 H) :
    ∃ S : Setup K P, ∀ᵐ ω ∂P, (fun (n : ℕ) x => H n x ω) = fun (n : ℕ) x => -S.H 0 n x ω := by
  obtain ⟨S, hS⟩ := Setup.exists_setup (HigherDimLQGMetric.DGZ.isWhiteNoise_neg hW) K
  refine ⟨S, ?_⟩
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ x, H n x ω = -S.H 0 n x ω := fun n => by
    have h1 := S.band_le (s := 0) (t := n) n.cast_nonneg
    rw [hS] at h1
    have h2 := HigherDimLQGMetric.DGZ.isBandVersion_neg h1
    simp only [neg_neg] at h2
    exact (hH n).ae_eq_forall h2
  filter_upwards [ae_all_iff.2 h] with ω h
  funext n x
  exact h n x

/-- E6b from E6. -/
theorem main_E6b_of_E6 (h : RT3.StE6) : RT3.StE6b := by
  intro d K hK a hd hSL Ω _ P W H hW hH
  have : NeZero d := ⟨by omega⟩
  obtain ⟨S, hS⟩ := exists_setup_neg ⟨K, hK⟩ hW hH
  filter_upwards [hS, h ⟨K, hK⟩ a hd hSL S] with ω h1 h2
  rw [h1]
  exact h2

/-- E6b from E3b. -/
theorem main_E6b_of (h : RT3.StE3b) : RT3.StE6b := main_E6b_of_E6 (main_E6_of h)

/-! ### Additional forms -/

/-- E5 in the words of the statements: for every band sequence of a smooth kernel, every `d ≥ 1`. -/
theorem osc_bands [NeZero d] (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K.1 H) : ∀ᵐ ω ∂P, Osc fun n x => H n x ω := by
  obtain ⟨S, hS⟩ := exists_setup_neg K hW hH
  filter_upwards [hS, main_E5 K S] with ω h1 h2
  rw [h1]
  exact h2

/-- `RT3.GoodBands` and `RT4.GoodBands` mean the same. -/
theorem goodBands_iff {H : ℕ → Space d → ℝ} {a : ℝ} : RT3.GoodBands H a ↔ RT4.GoodBands H a :=
  ⟨fun h => ⟨h.cont, h.osc, h.routes⟩, fun h => ⟨h.cont, h.osc, h.routes⟩⟩

/-- E6b with the word `RT4.GoodBands`. -/
theorem goodBands_RT4_of (h : RT3.StE3b) [NeZero d] (K : NoiseKernel d) (a : ℝ) (hd : 3 ≤ d) (hSL : SlopeBelow K a)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hH : IsBandSequence P W K.1 H) : ∀ᵐ ω ∂P, RT4.GoodBands (fun n x => H n x ω) a := by
  filter_upwards [main_E6b_of h K.1 K.2 a hd hSL P W H hW hH] with ω h1
  exact goodBands_iff.1 h1

end ThickPoints.Od
