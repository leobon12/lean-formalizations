import SmallParameterAllDim.G.Chain.Euclid

/-!
# G §6: node and edge counts of the endpoint chains (packet G2-P6b of PLAN-G)

Source: G, Lemma 6.1 Step 1 (p. 17): "There are at most `C_{κ,d} 2^{dn}` possible nodes at level `n` and at most
`C_{κ,d} 2^{2dn}` possible edges. These counts do not depend on `R` or `τ`."

For a slab `{z : horiz z ∈ [lo, lo + τ], |transv z| ≤ 2R}` (every `C(J_k, R)` and every reflected `C(1 - J_k, R)` lies in
one, `Jint_subset`), the level-`n` points of the plus chain lie in a finite set of at most `C 2^{dn}` points, and the level-`n`
edges `(z⁺_n, z⁺_{n+1})` in a finite set of at most `C' 2^{2dn}` pairs, with `C, C'` depending only on `d, κ, β`
(`chainPlus_nodes_card`, `chainPlus_edges_card`); likewise for the minus chain (`chainMinus_nodes_card`,
`chainMinus_edges_card`). Count: `t⁺_n ∈ h_n ℤ` takes at most `τ/h_n + 2 = 2^n/κ + 2` values; each of the `d - 1` transverse
coordinates is `m_n ⌊·⌉` with `|·| ≤ 2R/m_n = 2 ℓ_n^{-β} ≤ 2·2^n/κ^β`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace SmallParameterAllDim.G.Chain

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

/-- The node constant `(1/κ + 2) (4/κ^β + 5)^{d-1}`. -/
def nodeConst (d : ℕ) (κ β : ℝ) : ℝ := (1 / κ + 2) * (4 / κ ^ β + 5) ^ (d - 1)

theorem nodeConst_pos (d : ℕ) {κ β : ℝ} (hκ : 0 < κ) : 0 < nodeConst d κ β := by
  unfold nodeConst
  have : 0 < κ ^ β := Real.rpow_pos_of_pos hκ _
  positivity

/-- The node of the integer data `(k, j)`: `(h (k + 3), m j)`. -/
def nodeOf (h m : ℝ) (p : ℤ × (Fin d → ℤ)) : Rd d :=
  (h * ((p.1 : ℝ) + 3)) • e₁ d + WithLp.toLp 2 (fun i => m * (p.2 i : ℝ))

theorem card_Icc_le {a b : ℤ} (hab : a ≤ b + 1) : ((Finset.Icc a b).card : ℝ) ≤ (b : ℝ) + 1 - a := by
  rw [Int.card_Icc]
  have h0 : 0 ≤ b + 1 - a := by omega
  have : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h0]
  rw [show (((b + 1 - a).toNat : ℕ) : ℝ) = (((b + 1 - a).toNat : ℤ) : ℝ) by norm_cast, this]
  push_cast; rfl

/-- **Node count** (G p. 17): the level-`n` plus-chain points of a slab of length `τ` and radius `2R` lie in a finite set of
at most `nodeConst d κ β · 2^{dn}` points (independent of `τ`, `R`, `lo`). -/
theorem chainPlus_nodes_card (hd : 0 < d) {β κ : ℝ} (hκ : 0 < κ) (hβ1 : β ≤ 1) {τ R : ℝ} (hτ : 0 < τ)
    (hR : 0 < R) (lo : ℝ) (n : ℕ) :
    ∃ S : Finset (Rd d), (S.card : ℝ) ≤ nodeConst d κ β * 2 ^ (d * n) ∧
      ∀ z : Rd d, horiz z ∈ Icc lo (lo + τ) → ‖transv z‖ ≤ 2 * R → chainPlus β κ τ R z n ∈ S := by
  set h := τ * chainLen κ n with hh
  set m := chainMesh β κ R n with hm
  have hh0 : 0 < h := mul_pos hτ (chainLen_pos hκ n)
  have hm0 : 0 < m := chainMesh_pos hκ hR n
  have hκb : 0 < κ ^ β := Real.rpow_pos_of_pos hκ _
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- the transverse bound `Y = 2 · 2^n / κ^β`
  set Y : ℝ := 2 * 2 ^ n / κ ^ β with hY
  set K : ℕ := ⌈Y⌉₊ + 1 with hK
  set k₀ : ℤ := ⌊lo / h⌋
  set k₁ : ℤ := ⌊(lo + τ) / h⌋
  set T : Finset ℤ := Finset.Icc (-(K : ℤ)) K
  set D : Finset (ℤ × (Fin d → ℤ)) :=
    Finset.Icc k₀ k₁ ×ˢ Fintype.piFinset (fun i : Fin d => if (i : ℕ) = 0 then ({0} : Finset ℤ) else T)
  refine ⟨D.image (nodeOf h m), ?_, ?_⟩
  · -- the count
    have hk : k₀ ≤ k₁ + 1 := by
      have : k₀ ≤ k₁ := Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hh0.le)
      omega
    have c1 : ((Finset.Icc k₀ k₁).card : ℝ) ≤ (1 / κ + 2) * 2 ^ n := by
      refine (card_Icc_le hk).trans ?_
      have f1 : (k₁ : ℝ) ≤ (lo + τ) / h := Int.floor_le _
      have f2 : lo / h < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have hpow : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      have e : (lo + τ) / h - lo / h = 2 ^ n / κ := by
        have hl0 := chainLen_pos hκ n
        rw [← sub_div, add_sub_cancel_left, div_eq_div_iff hh0.ne' hκ.ne']
        simp only [h, chainLen]
        linear_combination (-(τ * κ)) * hpow
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have e2 : (1 / κ + 2) * 2 ^ n = 2 ^ n / κ + 2 * 2 ^ n := by field_simp
      linarith
    have cT : (T.card : ℝ) ≤ (4 / κ ^ β + 5) * 2 ^ n := by
      have hKK : -(K : ℤ) ≤ (K : ℤ) + 1 := by omega
      refine (card_Icc_le hKK).trans ?_
      have hKr : (K : ℝ) = (⌈Y⌉₊ : ℝ) + 1 := by simp only [K]; push_cast; ring
      push_cast
      rw [hKr]
      have : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by positivity)
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have e : (4 / κ ^ β + 5) * 2 ^ n = 2 * Y + 5 * 2 ^ n := by simp only [Y]; field_simp; ring
      linarith
    have cP : ((Fintype.piFinset (fun i : Fin d => if (i : ℕ) = 0 then ({0} : Finset ℤ) else T)).card : ℝ) ≤
        ((4 / κ ^ β + 5) * 2 ^ n) ^ (d - 1) := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [Fintype.card_piFinset, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Finset.card_singleton, Fin.val_succ, Nat.add_one_ne_zero, one_mul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) cT _
    calc ((D.image (nodeOf h m)).card : ℝ) ≤ D.card := by exact_mod_cast Finset.card_image_le
      _ = (Finset.Icc k₀ k₁).card *
            (Fintype.piFinset (fun i : Fin d => if (i : ℕ) = 0 then ({0} : Finset ℤ) else T)).card := by
          rw [Finset.card_product]; push_cast; rfl
      _ ≤ ((1 / κ + 2) * 2 ^ n) * ((4 / κ ^ β + 5) * 2 ^ n) ^ (d - 1) := by gcongr
      _ = nodeConst d κ β * 2 ^ (d * n) := by
          unfold nodeConst
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [mul_pow, show (d' + 1) * n = n + n * d' by ring, pow_add, pow_mul]
          ring
  · -- membership
    intro z hz hv
    rw [Finset.mem_image]
    refine ⟨(⌊horiz z / h⌋, fun i => round (transv z i / m)), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
    refine ⟨⟨Int.floor_le_floor (div_le_div_of_nonneg_right hz.1 hh0.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right hz.2 hh0.le)⟩, fun i => ?_⟩
    split_ifs with hi
    · have hi' : i = ⟨0, hd⟩ := Fin.ext hi
      have h0 : transv z i = 0 := by
        rw [hi', ← HigherDimLFPP.Lower.horiz_apply hd, HigherDimLFPP.Lower.horiz_transv hd]
      simp [h0]
    · -- `|round y| ≤ K`
      have hzi : |transv z i| ≤ 2 * R := by
        have := PiLp.norm_apply_le (transv z) i
        rw [Real.norm_eq_abs] at this
        linarith
      have hy : |transv z i / m| ≤ Y := by
        rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
        have hb : chainLen κ n ^ β = κ ^ β * ((1 / 2 : ℝ) ^ β) ^ n := chainLen_rpow hκ.le β n
        have h2b : ((1 / 2 : ℝ) ^ β) ^ n * 2 ^ n ≥ 1 := by
          rw [← mul_pow]
          have : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ β * 2 := by
            have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ β :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ1
            rw [Real.rpow_one] at h1
            linarith
          exact one_le_pow₀ this
        simp only [Y, m, chainMesh, hb]
        rw [div_mul_eq_mul_div, le_div_iff₀ hκb]
        have hq : 0 ≤ ((1 / 2 : ℝ) ^ β) ^ n := by positivity
        have p1 : 0 ≤ (((1 / 2 : ℝ) ^ β) ^ n * 2 ^ n - 1) * (2 * R * κ ^ β) :=
          mul_nonneg (by linarith) (by positivity)
        have p2 : 0 ≤ (2 * R - |transv z i|) * κ ^ β := mul_nonneg (by linarith) hκb.le
        nlinarith [p1, p2]
      have hr := abs_sub_round (transv z i / m)
      have hround : |(round (transv z i / m) : ℝ)| ≤ Y + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (round (transv z i / m) : ℝ) (transv z i / m)
        rw [abs_sub_comm] at hr
        linarith
      have hYK : Y + 1 / 2 ≤ (K : ℝ) := by
        simp only [K]; push_cast
        have := Nat.le_ceil Y
        linarith
      have hfin : |(round (transv z i / m) : ℝ)| ≤ (K : ℝ) := hround.trans hYK
      rw [abs_le] at hfin
      simp only [T, Finset.mem_Icc]
      constructor
      · have : (-(K : ℝ)) ≤ (round (transv z i / m) : ℝ) := hfin.1
        exact_mod_cast this
      · exact_mod_cast hfin.2

/-- **Edge count** (G p. 17): the level-`n` edges `(z⁺_n, z⁺_{n+1})` of a slab lie in a finite set of at most
`nodeConst² 2^d · 2^{2dn}` pairs (independent of `τ`, `R`, `lo`). -/
theorem chainPlus_edges_card (hd : 0 < d) {β κ : ℝ} (hκ : 0 < κ) (hβ1 : β ≤ 1) {τ R : ℝ} (hτ : 0 < τ)
    (hR : 0 < R) (lo : ℝ) (n : ℕ) :
    ∃ E : Finset (Rd d × Rd d), (E.card : ℝ) ≤ nodeConst d κ β ^ 2 * 2 ^ d * 2 ^ (2 * d * n) ∧
      ∀ z : Rd d, horiz z ∈ Icc lo (lo + τ) → ‖transv z‖ ≤ 2 * R →
        (chainPlus β κ τ R z n, chainPlus β κ τ R z (n + 1)) ∈ E := by
  obtain ⟨S₀, hS₀, hm₀⟩ := chainPlus_nodes_card hd hκ hβ1 hτ hR lo n
  obtain ⟨S₁, hS₁, hm₁⟩ := chainPlus_nodes_card hd hκ hβ1 hτ hR lo (n + 1)
  refine ⟨S₀ ×ˢ S₁, ?_, fun z hz hv => Finset.mem_product.mpr ⟨hm₀ z hz hv, hm₁ z hz hv⟩⟩
  rw [Finset.card_product]; push_cast
  have hc := nodeConst_pos d (β := β) hκ
  calc (S₀.card : ℝ) * S₁.card ≤ (nodeConst d κ β * 2 ^ (d * n)) * (nodeConst d κ β * 2 ^ (d * (n + 1))) := by
        gcongr
    _ = _ := by
        rw [show d * (n + 1) = d * n + d by ring, show 2 * d * n = d * n + d * n by ring, pow_add, pow_add]; ring

/-- **Node count for the minus chain.** -/
theorem chainMinus_nodes_card (hd : 0 < d) {β κ : ℝ} (hκ : 0 < κ) (hβ1 : β ≤ 1) {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (lo : ℝ) (n : ℕ) :
    ∃ S : Finset (Rd d), (S.card : ℝ) ≤ nodeConst d κ β * 2 ^ (d * n) ∧
      ∀ z : Rd d, horiz z ∈ Icc lo (lo + τ) → ‖transv z‖ ≤ 2 * R → chainMinus β κ τ R z n ∈ S := by
  obtain ⟨S, hS, hm⟩ := chainPlus_nodes_card hd hκ hβ1 hτ hR (1 - lo - τ) n
  have hc : ((S.image (fun x => e₁ d - x)).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_image_le
  refine ⟨S.image (fun x => e₁ d - x), hc.trans hS, fun z hz hv => ?_⟩
  refine Finset.mem_image.mpr ⟨_, hm (e₁ d - z) ?_ (by rwa [norm_transv_e₁_sub hd]), rfl⟩
  rw [horiz_e₁_sub hd]
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- **Edge count for the minus chain.** -/
theorem chainMinus_edges_card (hd : 0 < d) {β κ : ℝ} (hκ : 0 < κ) (hβ1 : β ≤ 1) {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (lo : ℝ) (n : ℕ) :
    ∃ E : Finset (Rd d × Rd d), (E.card : ℝ) ≤ nodeConst d κ β ^ 2 * 2 ^ d * 2 ^ (2 * d * n) ∧
      ∀ z : Rd d, horiz z ∈ Icc lo (lo + τ) → ‖transv z‖ ≤ 2 * R →
        (chainMinus β κ τ R z n, chainMinus β κ τ R z (n + 1)) ∈ E := by
  obtain ⟨S₀, hS₀, hm₀⟩ := chainMinus_nodes_card hd hκ hβ1 hτ hR lo n
  obtain ⟨S₁, hS₁, hm₁⟩ := chainMinus_nodes_card hd hκ hβ1 hτ hR lo (n + 1)
  refine ⟨S₀ ×ˢ S₁, ?_, fun z hz hv => Finset.mem_product.mpr ⟨hm₀ z hz hv, hm₁ z hz hv⟩⟩
  rw [Finset.card_product]; push_cast
  have hc := nodeConst_pos d (β := β) hκ
  calc (S₀.card : ℝ) * S₁.card ≤ (nodeConst d κ β * 2 ^ (d * n)) * (nodeConst d κ β * 2 ^ (d * (n + 1))) := by
        gcongr
    _ = _ := by
        rw [show d * (n + 1) = d * n + d by ring, show 2 * d * n = d * n + d * n by ring, pow_add, pow_add]; ring

end SmallParameterAllDim.G.Chain
