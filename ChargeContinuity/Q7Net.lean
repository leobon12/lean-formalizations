import ChargeContinuity.A1Growth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue

/-!
# `StQ7`, the net: rounded values on a grid

`exists_net`: the functions on `ℝ^d` with `|f| ≤ Y`, Lipschitz constant `Y`, and `f = 0` off the unit ball have a finite `κ`-net (in the sup norm) which consists of members of any given subclass, with at most `cnt d (Y + 1/κ)` elements; `cnt d ∈ 𝒯`.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace ChargeContinuity.Q7
open A1 (InT)

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- the bound of the number of elements -/
def cnt (d : ℕ) (X : ℝ) : ℝ := Real.exp ((8 * d * X ^ 2 + 5) ^ d * (8 * X ^ 2 + 5))

theorem inT_cnt (hd : 1 ≤ d) : InT (cnt d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : InT fun X : ℝ => X ^ 2 := InT.id.pow 2
  exact ((((h2.const_mul (c := 8 * d) (by linarith)).add (InT.const (c := 5) (by norm_num))).pow d).mul
    ((h2.const_mul (c := 8) (by norm_num)).add (InT.const (c := 5) (by norm_num)))).exp

/-- the grid point `k/n` -/
def gpt (n : ℕ) (k : Fin d → ℤ) : E d := WithLp.toLp 2 fun i => (k i : ℝ) / n

/-- every point of the unit ball is within `d/n` of a grid point with coordinates in `[-n,n]` -/
theorem exists_gpt {n : ℕ} (hn : 0 < n) {z : E d} (hz : ‖z‖ ≤ 1) :
    ∃ k ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n, ‖z - gpt n k‖ ≤ d / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => ⌊(n : ℝ) * z i⌋, ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : |z i| ≤ 1 := by simpa using (EuclideanSpace.norm_eq z ▸ PiLp.norm_apply_le z i : ‖z i‖ ≤ ‖z‖).trans hz
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    constructor
    · refine Int.le_floor.2 ?_
      push_cast; nlinarith
    · have : (⌊(n : ℝ) * z i⌋ : ℝ) ≤ (n : ℤ) := (Int.floor_le _).trans (by push_cast; nlinarith)
      exact_mod_cast this
  · have h1 : ∀ i, |(z - gpt n fun i => ⌊(n : ℝ) * z i⌋) i| ≤ 1 / n := fun i => by
      have e : (z - gpt n fun i => ⌊(n : ℝ) * z i⌋) i = ((n : ℝ) * z i - ⌊(n : ℝ) * z i⌋) / n := by
        simp only [gpt, PiLp.sub_apply]; field_simp
      rw [e, abs_of_nonneg (div_nonneg (sub_nonneg.2 (Int.floor_le _)) hn'.le)]
      gcongr
      linarith [Int.lt_floor_add_one ((n : ℝ) * z i)]
    set w := z - gpt n fun i => ⌊(n : ℝ) * z i⌋
    have h2 : ‖w‖ ≤ ∑ i, |w i| := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
      simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |w i|) fun i _ => abs_nonneg _
    refine h2.trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
    simp [div_eq_mul_inv]

/-- **The net.** -/
theorem exists_net {Y κ : ℝ} (hY : 1 ≤ Y) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (A : Set ((E d) → ℝ))
    (hb : ∀ f ∈ A, ∀ z, |f z| ≤ Y) (hl : ∀ f ∈ A, ∀ z w, |f z - f w| ≤ Y * ‖z - w‖) (h0 : ∀ f ∈ A, ∀ z, 1 ≤ ‖z‖ → f z = 0) :
    ∃ T : Finset ((E d) → ℝ), (T.card : ℝ) ≤ cnt d (Y + κ⁻¹) ∧ (∀ f ∈ T, f ∈ A) ∧ ∀ f ∈ A, ∃ g ∈ T, ∀ z, |f z - g z| ≤ κ := by
  classical
  set q : ℝ := 4 * Y / κ with hq
  have hq0 : 0 < q := by positivity
  set n : ℕ := ⌈d * q⌉₊ + 1 with hn
  set m : ℕ := ⌈q⌉₊ + 1 with hm
  have hn0 : (0 : ℝ) < n := by positivity
  set G := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n with hG
  let F : ((E d) → ℝ) → (G → ℤ) := fun f k => ⌊4 * f (gpt n k.1) / κ⌋
  set V := Fintype.piFinset fun _ : G => Finset.Icc (-(m : ℤ)) m with hV
  have hF : ∀ f ∈ A, F f ∈ V := fun f hf => by
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
    obtain ⟨h1, h2⟩ := abs_le.1 (hb f hf (gpt n k.1))
    have h3 : -q ≤ 4 * f (gpt n k.1) / κ := by rw [hq, ← neg_div]; gcongr; linarith
    have h4 : 4 * f (gpt n k.1) / κ ≤ q := by rw [hq]; gcongr
    have h5 : q ≤ m := (Nat.le_ceil q).trans (by rw [hm]; push_cast; linarith)
    constructor
    · refine Int.le_floor.2 ?_
      push_cast; linarith
    · have : (⌊4 * f (gpt n k.1) / κ⌋ : ℝ) ≤ (m : ℤ) := (Int.floor_le _).trans (by push_cast; linarith)
      exact_mod_cast this
  let r : (G → ℤ) → ((E d) → ℝ) := fun v => if h : ∃ f ∈ A, F f = v then h.choose else 0
  have hr : ∀ v, (∃ f ∈ A, F f = v) → r v ∈ A ∧ F (r v) = v := fun v h => by
    have : r v = h.choose := dite_eq_left h
    rw [this]; exact h.choose_spec
  refine ⟨(V.filter fun v => ∃ f ∈ A, F f = v).image r, ?_, ?_, ?_⟩
  · have c1 : ((V.filter fun v => ∃ f ∈ A, F f = v).image r).card ≤ (2 * m + 1) ^ (2 * n + 1) ^ d := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (le_of_eq ?_))
      have e : ∀ a : ℕ, (Finset.Icc (-(a : ℤ)) a).card = 2 * a + 1 := fun a => by rw [Int.card_Icc]; omega
      rw [hV, Fintype.card_piFinset, Finset.prod_const, e, Finset.card_univ, Fintype.card_coe, hG, Fintype.card_piFinset, Finset.prod_const, e, Finset.card_univ, Fintype.card_fin]
    set X := Y + κ⁻¹ with hX
    have hκ' : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).2 hκ1
    have hqX : q ≤ 2 * X ^ 2 := by
      rw [hq, div_eq_mul_inv, hX]; nlinarith [sq_nonneg (Y - κ⁻¹), sq_nonneg Y, sq_nonneg κ⁻¹]
    have hmX : (2 * m + 1 : ℝ) ≤ 8 * X ^ 2 + 5 := by
      have := Nat.ceil_lt_add_one hq0.le
      rw [hm]; push_cast; nlinarith
    have hnX : (2 * n + 1 : ℝ) ≤ 8 * d * X ^ 2 + 5 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ d * q by positivity)
      have h2 : d * q ≤ d * (2 * X ^ 2) := by gcongr
      rw [hn]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg X)]
    calc (((V.filter fun v => ∃ f ∈ A, F f = v).image r).card : ℝ) ≤ (2 * m + 1 : ℝ) ^ (2 * n + 1) ^ d := by exact_mod_cast c1
      _ ≤ Real.exp (2 * m + 1) ^ (2 * n + 1) ^ d := by gcongr; linarith [Real.add_one_le_exp (2 * m + 1 : ℝ)]
      _ = Real.exp ((2 * n + 1 : ℝ) ^ d * (2 * m + 1)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ cnt d X := Real.exp_le_exp.2 (by gcongr)
  · intro f hf
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
    exact (hr v (Finset.mem_filter.1 hv).2).1
  · intro f hf
    have hex : ∃ g ∈ A, F g = F f := ⟨f, hf, rfl⟩
    obtain ⟨h1, h2⟩ := hr _ hex
    refine ⟨r (F f), Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hF f hf, hex⟩), fun z => ?_⟩
    set g := r (F f)
    rcases le_total 1 ‖z‖ with hz | hz
    · rw [h0 f hf z hz, h0 g h1 z hz]; simpa using hκ.le
    obtain ⟨k, hk, hkz⟩ := exists_gpt (d := d) (n := n) (by omega) hz
    have h3 : ⌊4 * g (gpt n k) / κ⌋ = ⌊4 * f (gpt n k) / κ⌋ := congrFun h2 ⟨k, hk⟩
    have h4 := Int.abs_sub_lt_one_of_floor_eq_floor h3
    rw [← sub_div, abs_div, abs_of_pos hκ, div_lt_one hκ, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
    have h5 : Y * ‖z - gpt n k‖ ≤ κ / 4 := by
      have h6 : d * q ≤ n := (Nat.le_ceil _).trans (by rw [hn]; push_cast; linarith)
      calc Y * ‖z - gpt n k‖ ≤ Y * (d / n) := by gcongr
        _ ≤ κ / 4 := by
          rw [← mul_div_assoc, div_le_iff₀ hn0]
          have e : Y * d = κ / 4 * (d * q) := by rw [hq]; field_simp
          rw [e]; gcongr
    have h7 := (hl f hf z (gpt n k)).trans h5
    have h8 := (hl g h1 z (gpt n k)).trans h5
    rw [abs_le] at h7 h8 ⊢
    have h4 := abs_lt.1 (show |g (gpt n k) - f (gpt n k)| < κ / 4 by linarith)
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h4.1, h4.2]

end ChargeContinuity.Q7
