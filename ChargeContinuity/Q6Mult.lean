import ChargeContinuity.Q6Bd
import ChargeContinuity.Q6Cut

/-!
# The multiplier, for abstract sets

`d₀(z) = ‖z‖ - s₀`. `Data` lists what is needed from the sets and numbers; `IsMult` is the conclusion, with the specifications (i), (ii), (iii) of p. 31; `exists_mult`: `m = (1 - N'){1 + (B - 1)F} + N'{λ' + (λW̃ - λ')J'}` has them, and `log m` has all derivatives up to order `n` at most `C X^N`,
where `X` bounds `B`, the derivatives of `W̃`, and the reciprocals of `λ'`, `w₀`, `ι`, `σ`; `C`, `N` depend on the space and on `n` only.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Function
open scoped ContDiff Nat

namespace ChargeContinuity.Q6

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The hypotheses.** `Γ` = the traces of the two short geodesics at the entrances; `Lead` = the leads, stopped before the entrances; `Cen` = the optimizer `γ` (or a ball which contains it); `Slab` = the closed central slab; `W` = the smooth weight `W̃`; `σ` = the common gap. The sets need not be closed. -/
structure Data (O₁ Γ Lead Cen Slab : Set V) (W : V → ℝ) (s₀ w₀ ι σ lam lam' B : ℝ) : Prop where
  s₀_ge : 1 / 2 ≤ s₀
  w₀_pos : 0 < w₀
  ι_pos : 0 < ι
  σ_pos : 0 < σ
  lam'_pos : 0 < lam'
  lam'_le : lam' ≤ lam
  one_le_B : 1 ≤ B
  one_le_W : ∀ z, 1 ≤ W z
  lam_W : ∀ z, lam * W z ≤ 1 / 2
  hole : ∀ z ∈ O₁, 1 / 10 ≤ ‖z‖
  Γ_far : ∀ z ∈ Γ, ∀ z' ∉ O₁, σ ≤ dist z z'
  lead_far : ∀ z ∈ Lead, ∀ z' ∉ O₁, σ ≤ dist z z'
  lead_deep : ∀ z ∈ Lead, ‖z‖ - s₀ ≤ -(6 * w₀)
  cen_far : ∀ z ∈ Cen, ∀ z' ∉ O₁, σ ≤ dist z z'
  cen_deep : ∀ z ∈ Cen, ‖z‖ - s₀ ≤ -(6 * w₀)
  lead_slab : ∀ z ∈ Lead, ∀ z' ∈ Slab, σ ≤ dist z z'

/-- **The specifications of the multiplier**, p. 31. -/
structure IsMult (O₁ Γ Lead Cen Slab : Set V) (W : V → ℝ) (s₀ w₀ ι lam lam' B : ℝ) (m : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  ge : ∀ z, lam' ≤ m z
  le : ∀ z, m z ≤ B
  /-- (i), the barrier: off `O₁`, in `d₀ ≤ 3w₀`, `|z| ≥ 0.07` -/
  high : ∀ z ∉ O₁, ‖z‖ - s₀ ≤ 3 * w₀ → 7 / 100 ≤ ‖z‖ → m z = B
  /-- (i), the band `w₀ ≤ d₀ ≤ 2w₀` away from `Γ` -/
  band : ∀ z, w₀ ≤ ‖z‖ - s₀ → ‖z‖ - s₀ ≤ 2 * w₀ → (∀ y ∈ Γ, ι ≤ dist z y) → m z = B
  /-- (ii), the exterior paths are in `d₀ ≥ 6w₀` -/
  exterior : ∀ z, 5 * w₀ ≤ ‖z‖ - s₀ → m z = 1
  center : ∀ z, ‖z‖ ≤ 3 / 50 → m z = 1
  le_one : ∀ z ∈ Γ, m z ≤ 1
  /-- (ii), the discounts -/
  discount : ∀ z, m z < 1 → z ∈ O₁ ∧ ‖z‖ - s₀ < -(4 * w₀) ∧ 7 / 100 < ‖z‖
  lead : ∀ z ∈ Lead, m z = lam'
  /-- (iii) -/
  slab : ∀ z ∈ Slab, lam * W z ≤ m z
  cen : ∀ z ∈ Cen, m z ≤ lam * W z

/-! ### Products and sums of functions with bounds `Z^i` -/

theorem Bd.add_pow {n i j : ℕ} {Z : ℝ} {f g : V → ℝ} (hZ : 2 * 2 ^ n ≤ Z) (hf : Bd n (Z ^ i) f) (hg : Bd n (Z ^ j) g) : Bd n (Z ^ (i + j + 1)) fun x => f x + g x := by
  have hT : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hZ1 : 1 ≤ Z := by linarith
  refine (hf.add hg).mono ?_
  have h1 : Z ^ i ≤ Z ^ (i + j) := pow_le_pow_right₀ hZ1 (by omega)
  have h2 : Z ^ j ≤ Z ^ (i + j) := pow_le_pow_right₀ hZ1 (by omega)
  have h3 : 0 ≤ Z ^ (i + j) := by positivity
  rw [pow_succ]; nlinarith

theorem Bd.mul_pow {n i j : ℕ} {Z : ℝ} {f g : V → ℝ} (hZ : 2 * 2 ^ n ≤ Z) (hf : Bd n (Z ^ i) f) (hg : Bd n (Z ^ j) g) : Bd n (Z ^ (i + j + 1)) fun x => f x * g x := by
  have hT : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine (hf.mul hg).mono ?_
  have h3 : 0 ≤ Z ^ (i + j) := pow_nonneg (by linarith) _
  rw [mul_assoc, ← pow_add, pow_succ]; nlinarith

/-- **`StQ6` (b), abstract form.** -/
theorem exists_mult [FiniteDimensional ℝ V] (n : ℕ) : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (O₁ Γ Lead Cen Slab : Set V) (W : V → ℝ) (s₀ w₀ ι σ lam lam' B X : ℝ),
    Data O₁ Γ Lead Cen Slab W s₀ w₀ ι σ lam lam' B → 1 ≤ X → B ≤ X → 1 / lam' ≤ X → 1 / w₀ ≤ X → 1 / ι ≤ X → 1 / σ ≤ X → Bd n X W →
    ∃ m : V → ℝ, IsMult O₁ Γ Lead Cen Slab W s₀ w₀ ι lam lam' B m ∧ Bd n (C * X ^ N) fun z => Real.log (m z) := by
  obtain ⟨c, hc1, hc⟩ := exists_cutoff (V := V)
  let c' := ∑ j ∈ Finset.range (n + 1), c j
  have hcc : ∀ j ≤ n, c j ≤ c' := fun j hj => Finset.single_le_sum (f := c) (fun i _ => by linarith [hc1 i]) (Finset.mem_range.2 (by omega))
  have hc'1 : 1 ≤ c' := (hc1 0).trans (hcc 0 (Nat.zero_le _))
  have hT : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h100 : (1 : ℝ) ≤ 100 ^ (n + 1) := one_le_pow₀ (by norm_num)
  let K : ℝ := 2 * 2 ^ n * c' * 100 ^ (n + 1)
  have hK1 : 2 * 2 ^ n ≤ K := by
    have := one_le_mul_of_one_le_of_one_le hc'1 h100
    calc (2 : ℝ) * 2 ^ n = 2 * 2 ^ n * 1 := (mul_one _).symm
      _ ≤ 2 * 2 ^ n * (c' * 100 ^ (n + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = K := by ring
  have hn : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  refine ⟨(n ! : ℝ) ^ 2 * K ^ (26 * (2 * n + 1)), (n + 1) * (26 * (2 * n + 1)), one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (one_le_pow₀ (by linarith)), ?_⟩
  intro O₁ Γ Lead Cen Slab W s₀ w₀ ι σ lam lam' B X H hX hB hl hw hι hσ hW
  have hX0 : 0 < X := by linarith
  have inv_le : ∀ {t : ℝ}, 0 < t → 1 / t ≤ X → 1 / X ≤ t := fun ht h => by
    rw [div_le_iff₀ ht] at h; rw [div_le_iff₀ hX0]; linarith
  have hX1 : 1 / X ≤ 1 := by rw [div_le_iff₀ hX0]; linarith
  have hXp : 0 < 1 / X := one_div_pos.2 hX0
  have hw' := inv_le H.w₀_pos hw
  have hι' := inv_le H.ι_pos hι
  have hσ' := inv_le H.σ_pos hσ
  have hlam : 0 < lam := H.lam'_pos.trans_le H.lam'_le
  have hlam2 : lam ≤ 1 / 2 := by nlinarith [H.lam_W 0, H.one_le_W 0]
  have hs := H.s₀_ge
  have hw0 := H.w₀_pos
  set a : ℝ := 1 / X / 100 with ha
  have ha0 : 0 < a := by positivity
  have radial : ∀ x y : V, ‖x‖ - ‖y‖ ≤ dist x y ∧ ‖y‖ - ‖x‖ ≤ dist x y := fun x y =>
    ⟨by rw [dist_eq_norm]; exact norm_sub_norm_le x y, by rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le y x⟩
  -- the three cutoffs
  obtain ⟨F, hFs, hF01, hF1, hF0, hFb⟩ := hc
    ({z | z ∉ O₁ ∧ ‖z‖ - s₀ ≤ 3 * w₀ ∧ 7 / 100 ≤ ‖z‖} ∪ {z | w₀ ≤ ‖z‖ - s₀ ∧ ‖z‖ - s₀ ≤ 2 * w₀ ∧ ∀ y ∈ Γ, ι ≤ dist z y})
    (Γ ∪ {z | 5 * w₀ ≤ ‖z‖ - s₀} ∪ {z | ‖z‖ ≤ 3 / 50}) a ha0 (by
      rintro x (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) y ((hy | hy) | hy)
      · have := H.Γ_far y hy x h1; rw [dist_comm] at this; linarith
      · have h4 : 5 * w₀ ≤ ‖y‖ - s₀ := hy
        linarith [(radial x y).2]
      · have h4 : ‖y‖ ≤ 3 / 50 := hy
        linarith [(radial x y).1]
      · linarith [h3 y hy]
      · have h4 : 5 * w₀ ≤ ‖y‖ - s₀ := hy
        linarith [(radial x y).2]
      · have h4 : ‖y‖ ≤ 3 / 50 := hy
        linarith [(radial x y).1])
  obtain ⟨N, hNs, hN01, hN1, hN0, hNb⟩ := hc (Lead ∪ Cen) (O₁ᶜ ∪ {z | -(4 * w₀) ≤ ‖z‖ - s₀} ∪ {z | ‖z‖ ≤ 7 / 100}) a ha0 (by
      intro x hx y hy
      have h1 : ∀ z' ∉ O₁, σ ≤ dist x z' := hx.elim (H.lead_far x) (H.cen_far x)
      have h2 : ‖x‖ - s₀ ≤ -(6 * w₀) := hx.elim (H.lead_deep x) (H.cen_deep x)
      have h3 : 1 / 10 ≤ ‖x‖ := H.hole x (by by_contra h; have := h1 x h; rw [dist_self] at this; linarith [H.σ_pos])
      rcases hy with (hy | hy) | hy
      · linarith [h1 y hy]
      · have h4 : -(4 * w₀) ≤ ‖y‖ - s₀ := hy
        linarith [(radial x y).2]
      · have h4 : ‖y‖ ≤ 7 / 100 := hy
        linarith [(radial x y).1])
  obtain ⟨J, hJs, hJ01, hJ1, hJ0, hJb⟩ := hc Slab Lead a ha0 (fun x hx y hy => by
      have := H.lead_slab y hy x hx; rw [dist_comm] at this; linarith)
  -- the bounds
  let Z : ℝ := K * X ^ (n + 1)
  have hXn : 1 ≤ X ^ (n + 1) := one_le_pow₀ hX
  have hZ : 2 * 2 ^ n ≤ Z := hK1.trans (le_mul_of_one_le_right (by linarith) hXn)
  have hZ1 : 1 ≤ Z := by linarith
  have hXZ : X ≤ Z := (le_self_pow₀ hX (by omega)).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hcut : ∀ {ψ : V → ℝ}, ContDiff ℝ ∞ ψ → (∀ j x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ c j / a ^ j) → Bd n (Z ^ 1) ψ := fun hψ hb => by
    refine ⟨hψ, fun j hj x => (hb j x).trans ?_⟩
    have h1 : 1 / a = 100 * X := by rw [ha]; field_simp
    calc c j / a ^ j = c j * (100 * X) ^ j := by rw [← h1, one_div, inv_pow, div_eq_mul_inv]
      _ ≤ c' * (100 * X) ^ (n + 1) := mul_le_mul (hcc j hj) (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by linarith)
      _ ≤ (2 * 2 ^ n) * (c' * (100 * X) ^ (n + 1)) := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = Z ^ 1 := by simp only [Z, K]; rw [mul_pow]; ring
  have hconst : ∀ {t : ℝ}, |t| ≤ X → Bd n (Z ^ 1) fun _ : V => t := fun ht => (Bd.const n _).mono (by rw [pow_one]; exact ht.trans hXZ)
  have bF := hcut hFs hFb
  have bN := hcut hNs hNb
  have bJ := hcut hJs hJb
  have bW : Bd n (Z ^ 1) W := hW.mono (by rw [pow_one]; exact hXZ)
  have b1 : Bd n (Z ^ 1) fun _ : V => (1 : ℝ) := hconst (by rw [abs_one]; exact hX)
  have bm1 : Bd n (Z ^ 1) fun _ : V => (-1 : ℝ) := hconst (by rw [abs_neg, abs_one]; exact hX)
  have bB : Bd n (Z ^ 1) fun _ : V => B - 1 := hconst (by rw [abs_of_nonneg (by linarith [H.one_le_B])]; linarith)
  have hl2 : lam' ≤ 1 / 2 := H.lam'_le.trans hlam2
  have bl : Bd n (Z ^ 1) fun _ : V => lam := hconst (by rw [abs_of_pos hlam]; linarith)
  have bl' : Bd n (Z ^ 1) fun _ : V => lam' := hconst (by rw [abs_of_pos H.lam'_pos]; linarith)
  have bml' : Bd n (Z ^ 1) fun _ : V => -lam' := hconst (by rw [abs_neg, abs_of_pos H.lam'_pos]; linarith)
  let m : V → ℝ := fun z => (1 + -1 * N z) * (1 + (B - 1) * F z) + N z * (lam' + (lam * W z + -lam') * J z)
  have bm : Bd n (Z ^ 25) m := ((b1.add_pow hZ (bm1.mul_pow hZ bN)).mul_pow hZ (b1.add_pow hZ (bB.mul_pow hZ bF))).add_pow hZ
    (bN.mul_pow hZ (bl'.add_pow hZ (((bl.mul_pow hZ bW).add_pow hZ bml').mul_pow hZ bJ))) |>.mono (pow_le_pow_right₀ hZ1 (by norm_num))
  -- the values
  have hB1 := H.one_le_B
  have hP : ∀ z, 1 ≤ 1 + (B - 1) * F z ∧ 1 + (B - 1) * F z ≤ B := fun z =>
    ⟨by linarith [mul_nonneg (sub_nonneg.2 hB1) (hF01 z).1], by linarith [mul_le_of_le_one_right (sub_nonneg.2 hB1) (hF01 z).2]⟩
  have hlW : ∀ z, lam' ≤ lam * W z := fun z => H.lam'_le.trans (le_mul_of_one_le_right hlam.le (H.one_le_W z))
  have hQ : ∀ z, lam' ≤ lam' + (lam * W z + -lam') * J z ∧ lam' + (lam * W z + -lam') * J z ≤ lam * W z := fun z => by
    have h1 : 0 ≤ lam * W z + -lam' := by linarith [hlW z]
    exact ⟨by linarith [mul_nonneg h1 (hJ01 z).1], by linarith [mul_le_of_le_one_right h1 (hJ01 z).2]⟩
  have hmN0 : ∀ z, N z = 0 → m z = 1 + (B - 1) * F z := fun z h => by simp only [m, h]; ring
  have hmN1 : ∀ z, N z = 1 → m z = lam' + (lam * W z + -lam') * J z := fun z h => by simp only [m, h]; ring
  have hge : ∀ z, lam' ≤ m z := fun z => by
    have h1 := mul_le_mul_of_nonneg_left (show lam' ≤ 1 + (B - 1) * F z by linarith [(hP z).1]) (sub_nonneg.2 (hN01 z).2)
    have h2 := mul_le_mul_of_nonneg_left (hQ z).1 (hN01 z).1
    simp only [m]; linarith
  refine ⟨m, ⟨bm.1, hge, fun z => ?_, fun z h1 h2 h3 => ?_, fun z h1 h2 h3 => ?_, fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h => ?_⟩, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hP z).2 (sub_nonneg.2 (hN01 z).2)
    have h2 := mul_le_mul_of_nonneg_left (show lam' + (lam * W z + -lam') * J z ≤ B by linarith [(hQ z).2, H.lam_W z]) (hN01 z).1
    simp only [m]; linarith
  · rw [hmN0 z (hN0 z (.inl (.inl h1))), hF1 z (.inl ⟨h1, h2, h3⟩)]; ring
  · rw [hmN0 z (hN0 z (.inl (.inr (show -(4 * w₀) ≤ ‖z‖ - s₀ by linarith)))), hF1 z (.inr ⟨h1, h2, h3⟩)]; ring
  · rw [hmN0 z (hN0 z (.inl (.inr (show -(4 * w₀) ≤ ‖z‖ - s₀ by linarith)))), hF0 z (.inl (.inr h))]; ring
  · rw [hmN0 z (hN0 z (.inr (show ‖z‖ ≤ 7 / 100 by linarith))), hF0 z (.inr h)]; ring
  · have h1 := mul_le_mul_of_nonneg_left (show lam' + (lam * W z + -lam') * J z ≤ 1 by linarith [(hQ z).2, H.lam_W z]) (hN01 z).1
    have h2 : F z = 0 := hF0 z (.inl (.inl h))
    simp only [m, h2]; linarith
  · by_contra h1
    have h2 : N z = 0 := hN0 z (by
      by_contra h2
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_le] at h2
      exact h1 ⟨h2.1.1, h2.1.2, h2.2⟩)
    rw [hmN0 z h2] at h; linarith [(hP z).1]
  · rw [hmN1 z (hN1 z (.inl h)), hJ0 z h]; ring
  · have h2 := mul_le_mul_of_nonneg_left (show lam * W z ≤ 1 + (B - 1) * F z by linarith [(hP z).1, H.lam_W z]) (sub_nonneg.2 (hN01 z).2)
    simp only [m, hJ1 z h]; linarith
  · rw [hmN1 z (hN1 z (.inr h))]; exact (hQ z).2
  · have h25 : 1 ≤ Z ^ 25 := one_le_pow₀ hZ1
    refine (bm.log h25 (fun z => H.lam'_pos.trans_le (hge z)) fun z => ?_).mono ?_
    · exact (one_div_le_one_div_of_le H.lam'_pos (hge z)).trans (hl.trans (hXZ.trans (le_self_pow₀ hZ1 (by norm_num))))
    · have h2 : 2 * Z ^ 25 ≤ Z ^ 26 := by rw [pow_succ Z 25]; nlinarith
      calc _ ≤ (n ! : ℝ) ^ 2 * (Z ^ 26) ^ (2 * n + 1) := by gcongr
        _ = _ := by simp only [Z]; rw [← pow_mul, mul_pow, ← pow_mul]; ring

end ChargeContinuity.Q6
