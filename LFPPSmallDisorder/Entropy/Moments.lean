import LFPPSmallDisorder.Entropy.Modulus
import HigherDimLFPP.Var.Lemma22
import HigherDimLFPP.Var.Theorem11

/-!
# E3 — Moment bounds uniform in `m`: SD (5.20)–(5.23)

With `w_{n,m+1} = E sup_{E(f) ≤ 1} G_{m+1}(f)` (host `HigherDimLFPP.wN`) and
`β_{n,m+1} = 3 (w_{n,m+1}/4)^{4/3}` (host `HigherDimLFPP.betaN`):

* (5.20) the variance and sup bounds on the energy ball are the host's (`Var.gCov_self_le`,
  `Var.norm_le_sqrt_energy`); the scaling lower bound `β ≤ A` is host `Var.betaN_le_A`, the shell
  bound `A ≤ β/γ + 1 + c/(1 − γ³)` is host `Var.A_le_shell` (ext:HDLFPP-lem2.1);
* (5.21) `0 ≤ A_{n,m+1} − β_{n,m+1} ≤ C (1 + A_{n,m+1})^{1/2}` (`Moments.A_sub_betaN_le`), by the
  shell bound at `γ = 1 − τ`, `τ = (2 (1 + A)^{1/2})⁻¹`;
* (5.22) one level: `w_{1,m+1} ≤ 32 (2m)^{1/2}` (E2, `Modulus.Wg_one_toReal_le`), hence
  `β_{1,m+1} ≤ 768 m^{2/3}` (`Moments.betaN_one_le`) and `A_{1,m+1} ≤ C m^{2/3}`; subadditivity
  (host `Var.A_toReal_subadd`, SD (1.19)) gives `A_{n,m+1} ≤ C n m^{2/3}` (**`P_E3_A_le`**) and
  `w_{n,m+1} ≤ C m^{1/2} n^{3/4}` (`Moments.wN_le`);
* (5.23) `(A_{n,m+1} − β_{n,m+1}) / m^{2/3} → 0` as `m → ∞`, for every `n`
  (`Moments.tendsto_A_sub_betaN`).

Source: SD l. 1139–1169; LS-PROOFS-45 P45-5.6a–b.  Packet P-LS-E3 of `planning/PACKETS-LS.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd A wN eN betaN)

namespace Moments

/-- The constant of the shell bound at `γ = 1/2`. -/
def kShell : ℝ := 1 + HigherDimLFPP.Var.cShell / (1 - (1 / 2 : ℝ) ^ 3)

lemma kShell_nonneg : 0 ≤ kShell := by
  unfold kShell
  have := HigherDimLFPP.Var.cShell_pos
  have h : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 3 := by norm_num
  positivity

lemma two_le_succ {m : ℕ} (hm : 1 ≤ m) : 2 ≤ m + 1 := by omega

lemma one_le_rpow_two_thirds {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (m : ℝ) ^ (2 / 3 : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)

/-- **SD (5.22), one level** (volumetric entropy, E2): `w_{1,m+1} ≤ 32 (2m)^{1/2}`. -/
lemma wN_one_le {m : ℕ} (hm : 1 ≤ m) : wN 1 (m + 1) ≤ 32 * Real.sqrt (2 * m) := by
  have h := Modulus.Wg_one_toReal_le (n := 1) hm
  have e : (((2 ^ 1 * m : ℕ) : ℝ)) = 2 * m := by push_cast; ring
  rw [e] at h
  exact h

/-- `β_{1,m+1} ≤ 768 m^{2/3}`. -/
lemma betaN_one_le {m : ℕ} (hm : 1 ≤ m) : betaN 1 (m + 1) ≤ 768 * (m : ℝ) ^ (2 / 3 : ℝ) := by
  have hw := wN_one_le hm
  have hw0 := HigherDimLFPP.Var.wN_nonneg 1 (m + 1)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq : Real.sqrt (2 * m) ≤ 2 * Real.sqrt m := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have h1 : wN 1 (m + 1) / 4 ≤ 16 * Real.sqrt m := by
    have := Real.sqrt_nonneg (m : ℝ)
    linarith
  have h2 : (wN 1 (m + 1) / 4) ^ (4 / 3 : ℝ) ≤ (16 * Real.sqrt m) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : (16 * Real.sqrt m) ^ (4 / 3 : ℝ) = (16 : ℝ) ^ (4 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hm0]
    norm_num
  have h4 : (16 : ℝ) ^ (4 / 3 : ℝ) ≤ 256 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 16 by norm_num)
      (show (4 / 3 : ℝ) ≤ 2 by norm_num)
    rw [show (16 : ℝ) ^ (2 : ℝ) = 256 by norm_num] at this
    exact this
  have h5 : (0 : ℝ) ≤ (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hm0 _
  unfold betaN eN
  rw [h3] at h2
  nlinarith

/-- The shell bound at `γ = 1/2`: `A_{n,d} ≤ 2 β_{n,d} + kShell`. -/
lemma A_le_two_betaN {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : (A n d).toReal ≤ 2 * betaN n d + kShell := by
  have h := HigherDimLFPP.Var.A_le_shell hd n (γ := 1 / 2) le_rfl (by norm_num)
  unfold kShell
  have e : betaN n d / (1 / 2) = 2 * betaN n d := by ring
  rw [e] at h
  linarith

/-- `A_{1,m+1} ≤ (1536 + kShell) m^{2/3}`. -/
lemma A_one_le {m : ℕ} (hm : 1 ≤ m) :
    (A 1 (m + 1)).toReal ≤ (1536 + kShell) * (m : ℝ) ^ (2 / 3 : ℝ) := by
  have h1 := A_le_two_betaN (two_le_succ hm) 1
  have h2 := betaN_one_le hm
  have h3 := one_le_rpow_two_thirds hm
  have h4 := kShell_nonneg
  nlinarith

/-- Subadditivity (SD (1.19)): `A_{n,d} ≤ n A_{1,d}`. -/
lemma A_le_nat_mul {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : (A n d).toReal ≤ n * (A 1 d).toReal := by
  induction n with
  | zero =>
    have h : A 0 d = 0 := HigherDimLFPP.Var.Ag_zero
    simp [h]
  | succ k ih =>
    have h := HigherDimLFPP.Var.A_toReal_subadd hd k 1
    push_cast
    linarith

/-- **SD (5.22)**, first claim, with the explicit constant `1536 + kShell`. -/
theorem A_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (A n (m + 1)).toReal ≤ (1536 + kShell) * n * (m : ℝ) ^ (2 / 3 : ℝ) := by
  have h1 := A_le_nat_mul (two_le_succ hm) n
  have h2 := A_one_le hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (A n (m + 1)).toReal ≤ n * (A 1 (m + 1)).toReal := h1
    _ ≤ n * ((1536 + kShell) * (m : ℝ) ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h2 hn
    _ = (1536 + kShell) * n * (m : ℝ) ^ (2 / 3 : ℝ) := by ring

/-! ## SD (5.21): `0 ≤ A − β ≤ C (1 + A)^{1/2}` -/

/-- The constant of (5.21). -/
def cGap : ℝ := 2 + 2 * HigherDimLFPP.Var.cShell

lemma cGap_nonneg : 0 ≤ cGap := by
  unfold cGap; have := HigherDimLFPP.Var.cShell_pos; linarith

lemma betaN_nonneg (n d : ℕ) : 0 ≤ betaN n d := by
  unfold betaN; have := HigherDimLFPP.Var.eN_nonneg n d; linarith

/-- **SD (5.21)**: `0 ≤ A_{n,d} − β_{n,d} ≤ cGap (1 + A_{n,d})^{1/2}`, by the shell bound
(host `Var.A_le_shell`) at `γ = 1 − τ`, `τ = (2 (1 + A)^{1/2})⁻¹`. -/
theorem A_sub_betaN_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    0 ≤ (A n d).toReal - betaN n d ∧
      (A n d).toReal - betaN n d ≤ cGap * Real.sqrt (1 + (A n d).toReal) := by
  have hba := HigherDimLFPP.Var.betaN_le_A hd n
  refine ⟨sub_nonneg.2 hba, ?_⟩
  set a := (A n d).toReal with ha_def
  set b := betaN n d with hb_def
  set c := HigherDimLFPP.Var.cShell with hc_def
  have ha0 : 0 ≤ a := HigherDimLFPP.Var.A_toReal_nonneg n d
  have hb0 : 0 ≤ b := betaN_nonneg n d
  have hc0 : 0 < c := HigherDimLFPP.Var.cShell_pos
  set s := Real.sqrt (1 + a) with hs_def
  have hss : s * s = 1 + a := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hs_def, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hs0 : 0 < s := by linarith
  set τ := 1 / (2 * s) with hτ_def
  have hτ0 : 0 < τ := by positivity
  have hτs : τ * (2 * s) = 1 := by rw [hτ_def]; field_simp
  have hτ : τ ≤ 1 / 2 := by nlinarith
  have h := HigherDimLFPP.Var.A_le_shell hd n (γ := 1 - τ) (by linarith) (by linarith)
  rw [← ha_def, ← hb_def, ← hc_def] at h
  have hγ0 : 0 < 1 - τ := by linarith
  -- `b/γ ≤ b + 2τb`
  have h1 : b / (1 - τ) ≤ b + 2 * τ * b := by
    rw [div_le_iff₀ hγ0]
    have : 0 ≤ τ * (1 - 2 * τ) * b := by
      apply mul_nonneg (mul_nonneg hτ0.le (by linarith)) hb0
    nlinarith
  -- `c/(1 − γ³) ≤ c/τ = 2cs`
  have h2 : c / (1 - (1 - τ) ^ 3) ≤ 2 * c * s := by
    have hle : τ ≤ 1 - (1 - τ) ^ 3 := by
      have : (1 - τ) ^ 3 ≤ 1 - τ := by
        have h01 : 1 - τ ≤ 1 := by linarith
        nlinarith [mul_nonneg hγ0.le hγ0.le]
      linarith
    calc c / (1 - (1 - τ) ^ 3) ≤ c / τ := div_le_div_of_nonneg_left hc0.le hτ0 hle
      _ = 2 * c * s := by rw [hτ_def]; field_simp
  -- `2τb ≤ 2τa ≤ s`
  have h3 : 2 * τ * b ≤ s := by
    have : 2 * τ * b ≤ 2 * τ * a := by nlinarith
    have h4 : 2 * τ * a * s = a := by
      have : 2 * τ * a * s = a * (τ * (2 * s)) := by ring
      rw [this, hτs, mul_one]
    nlinarith
  unfold cGap
  rw [← hc_def]
  nlinarith

/-! ## SD (5.22), second claim: `w_{n,m+1} ≤ C m^{1/2} n^{3/4}` -/

/-- **SD (5.22)**, second claim. -/
theorem wN_le : ∃ C : ℝ, ∀ (m n : ℕ), 1 ≤ m →
    wN n (m + 1) ≤ C * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) := by
  set C0 : ℝ := 1536 + kShell with hC0
  have hC00 : 0 ≤ C0 := by have := kShell_nonneg; linarith
  refine ⟨4 * (C0 / 3) ^ (3 / 4 : ℝ), fun m n hm => ?_⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hw0 : 0 ≤ wN n (m + 1) / 4 := div_nonneg (HigherDimLFPP.Var.wN_nonneg n (m + 1)) (by norm_num)
  have hA := A_le hm n
  have hb := HigherDimLFPP.Var.betaN_le_A (two_le_succ hm) n
  have he : eN n (m + 1) ≤ (C0 / 3) * n * (m : ℝ) ^ (2 / 3 : ℝ) := by
    unfold betaN at hb; rw [← hC0] at hA; linarith
  have hw : wN n (m + 1) / 4 = (eN n (m + 1)) ^ (3 / 4 : ℝ) := by
    unfold eN
    rw [← Real.rpow_mul hw0]; norm_num
  have h1 : (eN n (m + 1)) ^ (3 / 4 : ℝ) ≤ ((C0 / 3) * n * (m : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (HigherDimLFPP.Var.eN_nonneg n (m + 1)) he (by norm_num)
  have h2 : ((C0 / 3) * n * (m : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
      (C0 / 3) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt m := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm0 _),
      Real.mul_rpow (by positivity) hn0, ← Real.rpow_mul hm0, Real.sqrt_eq_rpow]
    norm_num
  have : wN n (m + 1) = 4 * (wN n (m + 1) / 4) := by ring
  rw [this, hw]
  calc 4 * eN n (m + 1) ^ (3 / 4 : ℝ) ≤ 4 * ((C0 / 3) * n * (m : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
        linarith
    _ = 4 * (C0 / 3) ^ (3 / 4 : ℝ) * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [h2]; ring

/-! ## SD (5.23): `(A_{n,m+1} − β_{n,m+1}) / m^{2/3} → 0` -/

/-- **SD (5.23)**, for every fixed `n`. -/
theorem tendsto_A_sub_betaN (n : ℕ) :
    Tendsto (fun m : ℕ => ((A n (m + 1)).toReal - betaN n (m + 1)) / (m : ℝ) ^ (2 / 3 : ℝ))
      atTop (𝓝 0) := by
  set C0 : ℝ := 1536 + kShell with hC0
  have hC00 : 0 ≤ C0 := by have := kShell_nonneg; linarith
  set K : ℝ := C0 * n with hK
  have hK0 : 0 ≤ K := mul_nonneg hC00 (Nat.cast_nonneg n)
  set C' : ℝ := cGap * Real.sqrt (1 + K) with hC'
  have hlim : Tendsto (fun m : ℕ => C' * (m : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul C'
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact div_nonneg (sub_nonneg.2 (HigherDimLFPP.Var.betaN_le_A (two_le_succ hm) n))
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hp : (0 : ℝ) < (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm0 _
    have hp1 := one_le_rpow_two_thirds hm
    obtain ⟨-, hgap⟩ := A_sub_betaN_le (two_le_succ hm) n
    have hA : (A n (m + 1)).toReal ≤ K * (m : ℝ) ^ (2 / 3 : ℝ) := by
      have := A_le hm n; rw [hK, hC0]; linarith
    have hsq : Real.sqrt (1 + (A n (m + 1)).toReal) ≤
        Real.sqrt (1 + K) * (m : ℝ) ^ (1 / 3 : ℝ) := by
      have e : Real.sqrt (1 + K) * (m : ℝ) ^ (1 / 3 : ℝ) =
          Real.sqrt ((1 + K) * (m : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_eq_rpow ((m : ℝ) ^ (2 / 3 : ℝ)),
          ← Real.rpow_mul hm0.le]
        norm_num
      rw [e]
      apply Real.sqrt_le_sqrt
      nlinarith
    have key : (A n (m + 1)).toReal - betaN n (m + 1) ≤ C' * (m : ℝ) ^ (1 / 3 : ℝ) := by
      rw [hC', mul_assoc]
      exact hgap.trans (mul_le_mul_of_nonneg_left hsq cGap_nonneg)
    rw [div_le_iff₀ hp]
    have e : (m : ℝ) ^ (1 / 3 : ℝ) = (m : ℝ) ^ (-(1 / 3 : ℝ)) * (m : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hm0]; norm_num
    rw [e] at key
    linarith

end Moments

/-- **SD (5.22)**: `A_{n,m+1} ≤ C n m^{2/3}` uniformly in `m ≥ 1` and `n`. -/
theorem P_E3_A_le : ∃ C : ℝ, ∀ (m n : ℕ), 1 ≤ m → (A n (m + 1)).toReal ≤ C * n * (m : ℝ) ^ (2 / 3 : ℝ) :=
  ⟨1536 + Moments.kShell, fun _ n hm => Moments.A_le hm n⟩

end LFPPSmallDisorder
