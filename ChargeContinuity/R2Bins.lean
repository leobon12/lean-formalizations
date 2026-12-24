import ChargeContinuity.SkelRDef
import ChargeContinuity.P2Lev

/-!
# `StR2`, the bins

A bin is a depth `i ∈ [n,2n]`, a unit `u = 2^{-k}` and a colour of the lattice of the sites (the indices modulo `q`, `q·w > 24`). `exists_bins`: the list, its size, and every site of the shell with unit `s ∈ [2^{-B₁n}, 2^{-θn}]` is in one bin.
-/

set_option autoImplicit false
noncomputable section
open Set PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.R2
variable {d : ℕ}

/-- the shell of the sites -/
def Shl (z : Space d) : Prop := 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100

theorem lpt_apply (w A : ℝ) (m : Fin d → ℤ) (i : ℕ) (k : Fin d) : P2.lpt w A m i k = w * Skel.rad A i * m k := rfl

open Classical in
/-- the sites of the depth `i` in the shell with the colour `κ` -/
def cenF (w A : ℝ) (q i : ℕ) (κ : Fin d → Fin q) : Finset (Space d) :=
  ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-(⌈2 / (w * Skel.rad A i)⌉₊ : ℤ)) ⌈2 / (w * Skel.rad A i)⌉₊).filter fun m => (∀ k, m k % (q : ℤ) = (κ k : ℕ)) ∧ Shl (P2.lpt w A m i)).image fun m => P2.lpt w A m i

theorem mem_cenF {w A : ℝ} {q i : ℕ} {κ : Fin d → Fin q} {z : Space d} (h : z ∈ cenF w A q i κ) : ∃ m : Fin d → ℤ, (∀ k, m k % (q : ℤ) = (κ k : ℕ)) ∧ Shl z ∧ z = P2.lpt w A m i := by
  classical
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hm
  exact ⟨m, h1, h2, rfl⟩

theorem lpt_mem {w A : ℝ} (hw : 0 < w) (hA : 0 < A) {q : ℕ} (hq : 0 < q) {i : ℕ} {m : Fin d → ℤ} (h : Shl (P2.lpt w A m i)) : ∃ κ : Fin d → Fin q, P2.lpt w A m i ∈ cenF w A q i κ := by
  classical
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr := Skel.rad_pos hA i
  have h1 : ∀ k, (m k % (q : ℤ)).toNat < q := fun k => by
    have := Int.emod_lt_of_pos (m k) (by exact_mod_cast hq : (0 : ℤ) < q)
    have := Int.emod_nonneg (m k) hq'
    omega
  refine ⟨fun k => ⟨(m k % (q : ℤ)).toNat, h1 k⟩, Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => ?_, fun k => (Int.toNat_of_nonneg (Int.emod_nonneg (m k) hq')).symm, h⟩, rfl⟩⟩
  have h2 : |w * Skel.rad A i * (m k : ℝ)| ≤ 2 := by
    have h3 : |P2.lpt w A m i k| ≤ ‖P2.lpt w A m i‖ := by simpa using PiLp.norm_apply_le (P2.lpt w A m i) k
    rw [lpt_apply] at h3
    linarith [h.2]
  have h0 : 0 < w * Skel.rad A i := by positivity
  rw [abs_mul, abs_of_pos h0, ← le_div_iff₀' h0] at h2
  have h4 : |(m k : ℝ)| ≤ ⌈2 / (w * Skel.rad A i)⌉₊ := h2.trans (Nat.le_ceil _)
  have h5 : |m k| ≤ (⌈2 / (w * Skel.rad A i)⌉₊ : ℤ) := by exact_mod_cast h4
  exact Finset.mem_Icc.2 (abs_le.1 h5)

theorem cenF_apart {w A : ℝ} (hw : 0 < w) (hA : 0 < A) {q : ℕ} (hq : 24 < w * q) {i : ℕ} {κ : Fin d → Fin q} {z z' : Space d} (hz : z ∈ cenF w A q i κ) (hz' : z' ∈ cenF w A q i κ) (hne : z ≠ z') : 24 * Skel.rad A i < ‖z - z'‖ := by
  obtain ⟨m, h1, -, rfl⟩ := mem_cenF hz
  obtain ⟨m', h1', -, rfl⟩ := mem_cenF hz'
  have hr := Skel.rad_pos hA i
  obtain ⟨k, hk⟩ : ∃ k, m k ≠ m' k := by
    by_contra h
    push Not at h
    exact hne (by rw [funext h])
  have h2 : (q : ℤ) ∣ m k - m' k := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ((h1 k).trans (h1' k).symm))
  have h3 : (q : ℤ) ≤ |m k - m' k| := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hk)) ((dvd_abs _ _).2 h2)
  have h4 : (q : ℝ) ≤ |(m k : ℝ) - m' k| := by exact_mod_cast h3
  have h5 : |(P2.lpt w A m i - P2.lpt w A m' i) k| ≤ ‖P2.lpt w A m i - P2.lpt w A m' i‖ := by simpa using PiLp.norm_apply_le (P2.lpt w A m i - P2.lpt w A m' i) k
  have h6 : (P2.lpt w A m i - P2.lpt w A m' i) k = w * Skel.rad A i * ((m k : ℝ) - m' k) := by
    rw [PiLp.sub_apply, lpt_apply, lpt_apply]; ring
  rw [h6, abs_mul, abs_of_pos (by positivity)] at h5
  calc 24 * Skel.rad A i < w * q * Skel.rad A i := by gcongr
    _ = w * Skel.rad A i * q := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h5

theorem cenF_card {w A : ℝ} (hw : 0 < w) (hA : 1 < A) {q n i : ℕ} (hi : i ≤ 2 * n) (κ : Fin d → Fin q) : ((cenF w A q i κ).card : ℝ) ≤ (4 / w + 3) ^ d * (2 : ℝ) ^ (2 * d * Real.logb 2 A * n) := by
  classical
  have hA0 : 0 < A := by linarith
  have hr := Skel.rad_pos hA0 i
  set N := ⌈2 / (w * Skel.rad A i)⌉₊ with hN
  have h1 : (cenF w A q i κ).card ≤ (2 * N + 1) ^ d := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    refine Nat.pow_le_pow_left (le_of_eq ?_) _
    omega
  have h2 : 1 ≤ A ^ i := one_le_pow₀ hA.le
  have h3 : (Skel.rad A i)⁻¹ = A ^ i := by rw [Skel.rad, zpow_neg, inv_inv, zpow_natCast]
  have h4 : (N : ℝ) ≤ 2 / w * A ^ i + 1 := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans (le_of_eq ?_)
    rw [← h3]; field_simp
  have h5 : A ^ i ≤ A ^ (2 * n) := pow_le_pow_right₀ hA.le hi
  have h6 : (2 * N + 1 : ℝ) ≤ (4 / w + 3) * A ^ (2 * n) := by
    calc (2 * N + 1 : ℝ) ≤ 4 / w * A ^ i + 3 * 1 := by
          have : 2 * (2 / w * A ^ i) = 4 / w * A ^ i := by ring
          linarith
      _ ≤ 4 / w * A ^ (2 * n) + 3 * A ^ (2 * n) := by gcongr; exact h2.trans h5
      _ = _ := by ring
  have h7 : (A ^ (2 * n)) ^ d = (2 : ℝ) ^ (2 * d * Real.logb 2 A * n) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hA0]
    rw [← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
  calc ((cenF w A q i κ).card : ℝ) ≤ (2 * N + 1 : ℝ) ^ d := by exact_mod_cast h1
    _ ≤ ((4 / w + 3) * A ^ (2 * n)) ^ d := by gcongr
    _ = _ := by rw [mul_pow, h7]

theorem exists_bins {w A B₁ θ : ℝ} (hw : 0 < w) (hA : 1 < A) (hB : 0 ≤ B₁) (hθ : 0 ≤ θ) : ∃ D₃ C : ℝ, 0 ≤ D₃ ∧ 1 ≤ C ∧ ∀ n : ℕ, ∃ (nb : ℕ) (i : Fin nb → ℕ) (u : Fin nb → ℝ) (cen : Fin nb → Finset (Space d)),
    (nb : ℝ) ≤ C * (1 + n) ^ 2 ∧ (∀ j, 0 < u j ∧ IsBin A B₁ θ D₃ C n (i j) (u j) (cen j)) ∧
      ∀ (i₀ : ℕ) (m : Fin d → ℤ) (s : ℝ), n ≤ i₀ → i₀ ≤ 2 * n → Shl (P2.lpt w A m i₀) → (2 : ℝ) ^ (-(B₁ * n)) ≤ s → s ≤ (2 : ℝ) ^ (-(θ * n)) → ∃ j, i j = i₀ ∧ u j ≤ s ∧ s < 2 * u j ∧ P2.lpt w A m i₀ ∈ cen j := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (24 / w)
  have hq1 : 24 < w * q := by rwa [div_lt_iff₀' hw] at hq
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := (by positivity : (0 : ℝ) < 24 / w).trans hq
    exact_mod_cast this
  have hq1' : (1 : ℝ) ≤ (q : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hq0)
  have hw4 : 0 < 4 / w := by positivity
  have hc1 : (1 : ℝ) ≤ (4 / w + 3) ^ d := one_le_pow₀ (by linarith)
  have hlog : 0 ≤ Real.logb 2 A := Real.logb_nonneg one_lt_two hA.le
  refine ⟨2 * d * Real.logb 2 A, (B₁ + 2) * q ^ d + (4 / w + 3) ^ d, by positivity, by nlinarith, fun n => ?_⟩
  set J : Finset (ℕ × ℕ × (Fin d → Fin q)) := (Finset.Icc n (2 * n) ×ˢ Finset.range (⌊B₁ * n⌋₊ + 2) ×ˢ Finset.univ).filter fun x => (2 : ℝ) ^ (-(B₁ * n)) / 2 ≤ (2 : ℝ)⁻¹ ^ x.2.1 ∧ (2 : ℝ)⁻¹ ^ x.2.1 ≤ (2 : ℝ) ^ (-(θ * n)) with hJ
  let e : Fin J.card ≃ J := J.equivFin.symm
  refine ⟨J.card, fun j => (e j).1.1, fun j => (2 : ℝ)⁻¹ ^ (e j).1.2.1, fun j => cenF w A q (e j).1.1 (e j).1.2.2, ?_, fun j => ⟨by positivity, ?_⟩, fun i₀ m s hi hi' hs h1 h2 => ?_⟩
  · have h1 : J.card ≤ (n + 1) * ((⌊B₁ * n⌋₊ + 2) * q ^ d) := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.card_Icc]
      congr 1; omega
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : ((⌊B₁ * n⌋₊ : ℕ) : ℝ) ≤ B₁ * n := Nat.floor_le (by positivity)
    calc (J.card : ℝ) ≤ (n + 1) * ((⌊B₁ * n⌋₊ + 2) * q ^ d) := by exact_mod_cast h1
      _ ≤ (n + 1) * (((B₁ + 2) * (1 + n)) * q ^ d) := by gcongr; nlinarith
      _ = (B₁ + 2) * q ^ d * (1 + n) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (e j).2
    obtain ⟨h4, -⟩ := Finset.mem_product.1 h1
    have h5 := Finset.mem_Icc.1 h4
    refine ⟨h5, h2, h3, (cenF_card hw hA h5.2 _).trans ?_, fun z hz => (mem_cenF hz).choose_spec.2.1, fun z hz z' hz' => cenF_apart hw hA0 hq1 hz hz'⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ (B₁ + 2) * (q : ℝ) ^ d := by positivity
    linarith
  · have hs0 : 0 < s := lt_of_lt_of_le (by positivity) h1
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hs0 one_lt_two
    have hθn : 0 ≤ θ * n := by positivity
    have hs1 : s ≤ 1 := h2.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
    have hk0 : k ≤ 0 := by
      by_contra h
      have : (2 : ℝ) ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ (1 : ℤ) := (zpow_one _).symm
          _ ≤ _ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
    obtain ⟨l, hl⟩ : ∃ l : ℕ, k = -(l : ℤ) := ⟨(-k).toNat, by omega⟩
    have hu : (2 : ℝ)⁻¹ ^ l = 2 ^ k := by rw [hl, zpow_neg, zpow_natCast, inv_pow]
    have hk2' : s < 2 * (2 : ℝ)⁻¹ ^ l := by rw [hu]; rw [zpow_add_one₀ two_ne_zero] at hk2; linarith
    have hl2 : l < ⌊B₁ * n⌋₊ + 2 := by
      have h3 : (2 : ℝ) ^ (-(B₁ * n)) < 2 ^ (1 - (l : ℝ)) := by
        refine (h1.trans_lt hk2').trans_eq ?_
        rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast, inv_pow]; rfl
      have h4 := (Real.rpow_lt_rpow_left_iff one_lt_two).1 h3
      have h5 := Nat.lt_floor_add_one (B₁ * n)
      have h6 : (l : ℝ) < ⌊B₁ * n⌋₊ + 2 := by linarith
      exact_mod_cast h6
    obtain ⟨κ, hκ⟩ := lpt_mem hw hA0 hq0 hs
    have hmem : (i₀, l, κ) ∈ J := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hi, hi'⟩, Finset.mem_product.2 ⟨Finset.mem_range.2 hl2, Finset.mem_univ _⟩⟩, by dsimp only; linarith, by dsimp only; rw [hu]; exact hk1.trans h2⟩
    refine ⟨e.symm ⟨_, hmem⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [Equiv.apply_symm_apply]
    · rw [hu]; exact hk1
    · exact hk2'
    · exact hκ

end ChargeContinuity.R2
