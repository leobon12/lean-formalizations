import LFPPSmallDisorder.Hess.SiteBalanceConc
import LFPPSmallDisorder.Hess.RMT.EdgeCount

/-!
# H6b — site balance (Proposition SL (ii)) and Lemma A2: a balanced direction above the edge, at speed `m²`

Packet P-LS-H6b (ruling LS18, re-plan after `planning/reports/P-LS-H7.md`) of `planning/PACKETS-LS.md`; LS-HESS §5
Proposition SL (both halves), §6 Lemma A2 (blueprint `blueprint/LS-HESS.md` L420–L536, HR7–HR11).

**Headline** `P_H6_balanced_vector_whp` (ruling LS18 text verbatim), unconditional: the early-start form
`P_H6_balanced_vector_whp_of` (H5's probe headline as the hypothesis `hH5`) with the landed H5 headline
`P_H5_edge_count_lower` (`Hess/RMT/EdgeCount.lean`) plugged in. For `A(ζ) = σ ⊕_j G_j(ζ) − tL ⊗ I_m`, every `β > 0` and every subspace `V` of
codimension `≤ M`, except with probability `≤ exp(−c₂ m²)` there is `x ∈ V \ {0}` with
`x·A x ≥ (𝖾 − δ)|x|²` and `|M |P_j x|² − |x|²| ≤ β|x|²` for every site `j`.

**Route** (SIMPLER than LS-HESS §5.3: no `E‖A‖` bound, no compression of a functional calculus).
1. *Windows.* Split `[𝖾 − δ, 𝖾 − δ/2]` into `K` windows `[a_r, a_r + w)`, `w = δ/(2K)`, with Lipschitz cutoffs
   `f_r = cutoff a_r w` (`0` below `a_r`, `1` above `a_r + w`).
2. *Speed-`m²` balance of the uncompressed traces* (Prop SL (ii) for `A`): for every `r, j`,
   `|Tr(P_j f_r(A)) − E Tr(P_0 f_r(A))| ≤ θm` except with probability `2 exp(−θ²w²m²/(4σ²))` (RM8
   `modelTr_dev_le`, RM10 `integral_modelTr_eq`).
3. *Count* (Prop SL (i)): `N_⊤(A, 𝖾 − δ/2) ≥ c₁ mM` except with probability `exp(−c₁m²)` (H6's
   `P_H6_edge_count_whp_of` at `δ/2`, `V = ⊤`), so `#{λ_i ≥ a_r} ≥ c₁ mM` (`edgeCountOn_top_le_card`).
4. *Pigeonhole* (`exists_sparse_window`): some window holds `≤ mM/K` eigenvalues; there the spectral projection
   `1_{λ ≥ a_r}(A)` and `f_r(A)` have site traces within `mM/K` of each other.
5. *Compression, exactly* (RM9 in trace form): an orthonormal basis `φ` of `W = specSub ⊓ V` (codimension `≤ M` in the
   spectral subspace) has `Tr(P_j Π_W) ∈ [Tr(P_j 1_{λ ≥ a_r}(A)) − M, Tr(P_j 1_{λ ≥ a_r}(A))]`
   (`sum_sq_le_of_mem_specSub` and `Σ_j` of both sides).
6. *Lemma A2* (`exists_signs_balanced`): `x = Σ ε_l φ_l` with `Σ_j (|P_j x|² − Tr P_jΠ_W)² ≤ 2 dim W`.
   (`exists_balanced_of_dev` is steps 4–6 for one matrix; `balance_arith` is the final inequality.)

**Node → declaration map.** `HESS:RM7` → `SiteBalance.frob_fCalc_sub_le`, `SiteBalance.sq_siteTr_sub_le`;
`HESS:RM8` → `SiteBalance.modelTr_dev_le` (with `lipschitz_modelTr`); `HESS:RM9` → `SiteBalance.sum_sq_le_of_mem_specSub`
with `SpectralPoint.finrank_le_finrank_inf_add` (exact cost `M`, inside `exists_balanced_of_dev`); `HESS:RM10` →
`SiteBalance.integral_modelTr_eq` (with `siteTr_submatrix_prodCongr`); `HESS:propSL#compression-means` →
`SiteBalance.exists_balanced_of_dev` (steps 4–5; the means are never compressed); `HESS:propSL#deviation` →
`SiteBalance.modelTr_dev_le` applied to the `K·M` traces in `P_H6_balanced_vector_whp_of`; `HESS:propSL` (both halves,
uncompressed (ii) + compressed in trace form) → `P_H6_balanced_vector_whp_of` (with `P_H6_edge_count_whp_of` for (i));
`HESS:lemA2#sign-variance` → `SiteBalance.sum_sum_signDev_sq_le`; `HESS:lemA2` → `SiteBalance.exists_signs_balanced`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace LFPPSmallDisorder

namespace SiteBalance

section Cutoff

/-- The window cutoff: `0` below `a`, `1` above `a + w`, linear in between. -/
def cutoff (a w : ℝ) (x : ℝ) : ℝ := min 1 (max ((x - a) / w) 0)

theorem cutoff_lip {a w : ℝ} (hw : 0 < w) (x y : ℝ) : |cutoff a w x - cutoff a w y| ≤ w⁻¹ * |x - y| := by
  unfold cutoff
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ((abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_))
  rw [← sub_div, abs_div, abs_of_pos hw, sub_sub_sub_cancel_right]
  ring

theorem cutoff_nonneg (a w x : ℝ) : 0 ≤ cutoff a w x := le_min zero_le_one (le_max_right _ _)

theorem cutoff_le_one (a w x : ℝ) : cutoff a w x ≤ 1 := min_le_left _ _

theorem cutoff_eq_zero {a w x : ℝ} (hw : 0 < w) (hx : x ≤ a) : cutoff a w x = 0 := by
  unfold cutoff
  have : (x - a) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem cutoff_eq_one {a w x : ℝ} (hw : 0 < w) (hx : a + w ≤ x) : cutoff a w x = 1 := by
  unfold cutoff
  have : 1 ≤ (x - a) / w := by rw [le_div_iff₀ hw]; linarith
  rw [max_eq_left (by linarith), min_eq_left this]

end Cutoff

section Window

variable {κ : Type} [Fintype κ]

/-- **Pigeonhole over `K` disjoint windows** `[b + r w, b + r w + w)`: one of them holds `≤ |κ|/K` of the
values `λ_i`. -/
theorem exists_sparse_window (lam : κ → ℝ) (b : ℝ) {w : ℝ} (hw : 0 < w) {K : ℕ} (hK : 0 < K) :
    ∃ r : Fin K, K * (Finset.univ.filter fun i => b + r * w ≤ lam i ∧ lam i < b + r * w + w).card ≤
      Fintype.card κ := by
  classical
  set P : Fin K → κ → Prop := fun r i => b + r * w ≤ lam i ∧ lam i < b + r * w + w with hP
  have hone : ∀ i, (Finset.univ.filter fun r => P r i).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.2 fun r hr r' hr' => ?_
    have h1 := (Finset.mem_filter.1 hr).2
    have h2 := (Finset.mem_filter.1 hr').2
    simp only [hP] at h1 h2
    have a1 : (r : ℝ) * w < (r' + 1) * w := by linarith
    have a2 : (r' : ℝ) * w < (r + 1) * w := by linarith
    have b1 : (r : ℝ) < r' + 1 := lt_of_mul_lt_mul_right a1 hw.le
    have b2 : (r' : ℝ) < r + 1 := lt_of_mul_lt_mul_right a2 hw.le
    have c1 : (r : ℕ) < r' + 1 := by exact_mod_cast b1
    have c2 : (r' : ℕ) < r + 1 := by exact_mod_cast b2
    exact Fin.ext (by omega)
  have hsum : ∑ r : Fin K, (Finset.univ.filter fun i => P r i).card ≤ Fintype.card κ := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ r : Fin K, (if P r i then 1 else 0) = ∑ i : κ, (Finset.univ.filter fun r => P r i).card := by
          simp only [Finset.card_filter]
      _ ≤ ∑ _i : κ, 1 := Finset.sum_le_sum fun i _ => hone i
      _ = Fintype.card κ := by simp
  have hle : ∑ r : Fin K, K * (Finset.univ.filter fun i => P r i).card ≤ ∑ _r : Fin K, Fintype.card κ := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left K hsum
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨r, hr⟩

end Window

section Deterministic

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- **Steps 4–6 for one matrix** (compression-means in trace form, RM9 exactly, Lemma A2). Suppose the site traces
`Tr(P_j f(A))` of the cutoff `f = cutoff a w` are all within `ε` of a common `μ`, and the window `[a, a + w)` holds
`≤ N` eigenvalues. Then every `V` of codimension `≤ r` contains `x` with `|x|² = k ≥ #{λ_i ≥ a} − r`,
`x·Ax ≥ a|x|²` and `|n |P_j x|² − |x|²| ≤ n(√(2k) + 2(ε + r + N))` (`n = |ι|` sites). -/
theorem exists_balanced_of_dev {A : Matrix (ι × α) (ι × α) ℝ} (hA : A.IsHermitian) (V : Submodule ℝ (ι × α → ℝ))
    {r : ℕ} (hV : Fintype.card (ι × α) ≤ Module.finrank ℝ V + r) {a w μ ε N : ℝ} (hw : 0 < w)
    (hdev : ∀ j, |siteTr hA.eigenvectorBasis hA.eigenvalues (cutoff a w) j - μ| ≤ ε)
    (hwin : ((Finset.univ.filter fun i => a ≤ hA.eigenvalues i ∧ hA.eigenvalues i < a + w).card : ℝ) ≤ N) :
    ∃ x ∈ V, ∃ k : ℕ, (Finset.univ.filter fun i => a ≤ hA.eigenvalues i).card ≤ k + r ∧ x ⬝ᵥ x = k ∧
      a * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x ∧
      ∀ j, |(Fintype.card ι : ℝ) * ∑ b, x (j, b) ^ 2 - x ⬝ᵥ x| ≤
        Fintype.card ι * (Real.sqrt (2 * k) + 2 * (ε + r + N)) := by
  classical
  set v := hA.eigenvectorBasis with hvdef
  set lam := hA.eigenvalues with hlamdef
  have hv : IsEig A v lam := isEig_eigenvectorBasis hA
  set I := Finset.univ.filter fun i => a ≤ lam i with hI
  set W : Submodule ℝ (ι × α → ℝ) := specSub v lam a ⊓ V with hW
  obtain ⟨k, φ, hkW, hφW, hφ⟩ : ∃ k : ℕ, ∃ φ : Fin k → ι × α → ℝ, k = Module.finrank ℝ W ∧
      (∀ l, φ l ∈ W) ∧ ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0 := by
    obtain ⟨φ, h1, h2⟩ := exists_orthonormal_family W
    exact ⟨_, φ, rfl, h1, h2⟩
  have hk : I.card ≤ k + r := by
    rw [hkW]
    exact (card_le_finrank_specSub v lam a).trans (SpectralPoint.finrank_le_finrank_inf_add hV)
  -- site weights of the eigenvectors
  set sv : ι × α → ι → ℝ := fun i j => ∑ b, (v i).ofLp (j, b) ^ 2 with hsv
  have hsv0 : ∀ i j, 0 ≤ sv i j := fun i j => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hsvsum : ∀ i, ∑ j, sv i j = 1 := by
    intro i
    have h := ob_dot v i i
    simp only [↓reduceIte, dotProduct] at h
    rw [← h, Fintype.sum_prod_type]
    simp [hsv, sq]
  have hsv1 : ∀ i j, sv i j ≤ 1 := by
    intro i j
    rw [← hsvsum i]
    exact Finset.single_le_sum (f := fun j => sv i j) (fun j _ => hsv0 i j) (Finset.mem_univ j)
  set TU : ι → ℝ := fun j => ∑ i ∈ I, sv i j with hTU
  set Tφ : ι → ℝ := fun j => ∑ l, siteDot (φ l) (φ l) j with hTφ
  set T : ι → ℝ := fun j => siteTr v lam (cutoff a w) j with hT
  have hTφU : ∀ j, Tφ j ≤ TU j := by
    intro j
    have h1 : Tφ j = ∑ b, ∑ l, φ l (j, b) ^ 2 := by
      simp only [hTφ, siteDot, sq]
      rw [Finset.sum_comm]
    have h2 : TU j = ∑ b, ∑ i ∈ I, (v i).ofLp (j, b) ^ 2 := by
      simp only [hTU, hsv]
      rw [Finset.sum_comm]
    rw [h1, h2]
    exact Finset.sum_le_sum fun b _ => sum_sq_le_of_mem_specSub hφ (fun l => (hφW l).1) (j, b)
  have hsumφ : ∑ j, Tφ j = k := by
    simp only [hTφ]
    rw [Finset.sum_comm]
    simp [sum_siteDot, hφ]
  have hsumU : ∑ j, TU j = I.card := by
    simp only [hTU]
    rw [Finset.sum_comm]
    simp [hsvsum]
  have hTUT : ∀ j, 0 ≤ TU j - T j ∧ TU j - T j ≤ N := by
    intro j
    have hd : TU j - T j = ∑ i, ((if a ≤ lam i then 1 else 0) - cutoff a w (lam i)) * sv i j := by
      simp only [hTU, hT, siteTr, hI, Finset.sum_filter, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, hsv]
    have hc : ∀ i, 0 ≤ (if a ≤ lam i then (1 : ℝ) else 0) - cutoff a w (lam i) ∧
        (if a ≤ lam i then (1 : ℝ) else 0) - cutoff a w (lam i) ≤
          if a ≤ lam i ∧ lam i < a + w then 1 else 0 := by
      intro i
      by_cases h1 : a ≤ lam i
      · by_cases h2 : lam i < a + w
        · simp only [h1, h2, and_self, ↓reduceIte]
          exact ⟨by linarith [cutoff_le_one a w (lam i)], by linarith [cutoff_nonneg a w (lam i)]⟩
        · simp only [h1, h2, and_false, ↓reduceIte, cutoff_eq_one hw (not_lt.1 h2), sub_self, le_refl,
            and_self]
      · simp only [h1, false_and, ↓reduceIte, cutoff_eq_zero hw (not_le.1 h1).le, sub_self, le_refl, and_self]
    refine ⟨?_, ?_⟩
    · rw [hd]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1 (hsv0 i j)
    · rw [hd]
      calc ∑ i, ((if a ≤ lam i then 1 else 0) - cutoff a w (lam i)) * sv i j
          ≤ ∑ i, (if a ≤ lam i ∧ lam i < a + w then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ((if a ≤ lam i then 1 else 0) - cutoff a w (lam i)) * sv i j
                ≤ ((if a ≤ lam i then 1 else 0) - cutoff a w (lam i)) * 1 :=
                  mul_le_mul_of_nonneg_left (hsv1 i j) (hc i).1
              _ ≤ _ := by rw [mul_one]; exact (hc i).2
        _ = ((Finset.univ.filter fun i => a ≤ lam i ∧ lam i < a + w).card : ℝ) := by
            rw [Finset.card_filter]; push_cast; rfl
        _ ≤ N := hwin
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hwin
  have hUφ : ∀ j, TU j - Tφ j ≤ r := by
    intro j
    have h1 : TU j - Tφ j ≤ ∑ j', (TU j' - Tφ j') :=
      Finset.single_le_sum (f := fun j' => TU j' - Tφ j') (fun j' _ => sub_nonneg.2 (hTφU j'))
        (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib, hsumU, hsumφ] at h1
    have h2 : (I.card : ℝ) ≤ k + r := by exact_mod_cast hk
    linarith
  have hdevφ : ∀ j, |Tφ j - μ| ≤ ε + r + N := by
    intro j
    have h1 := abs_le.1 (hdev j)
    have h2 := hTUT j
    have h3 := hUφ j
    have h4 := hTφU j
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le]
    constructor <;> simp only [hT] at h2 <;> linarith [h1.1, h1.2]
  obtain ⟨s, hs, hsbal⟩ := exists_signs_balanced φ hφ
  set x : ι × α → ℝ := ∑ l, s l • φ l with hx
  have hxW : x ∈ W := Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hφW l)
  have hxx : x ⬝ᵥ x = k := dot_sum_signs hφ hs
  have hxjb : ∀ j b, x (j, b) = ∑ l, s l * φ l (j, b) := by
    intro j b
    simp [hx, Finset.sum_apply]
  refine ⟨x, hxW.2, k, hk, hxx, le_dot_mulVec_of_mem_specSub hv hxW.1, fun j => ?_⟩
  -- balance at site `j`
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hd : (∑ b, x (j, b) ^ 2 - Tφ j) ^ 2 ≤ 2 * k := by
    have h1 := Finset.single_le_sum (f := fun j => (∑ b, (∑ l, s l * φ l (j, b)) ^ 2 -
      ∑ l, siteDot (φ l) (φ l) j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
    simp only [hxjb, hTφ]
    linarith
  have hd' : |∑ b, x (j, b) ^ 2 - Tφ j| ≤ Real.sqrt (2 * k) := Real.abs_le_sqrt hd
  have hnT : n * Tφ j - k = ∑ j', (Tφ j - Tφ j') := by
    rw [Finset.sum_sub_distrib, hsumφ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnT' : |n * Tφ j - k| ≤ n * (2 * (ε + r + N)) := by
    rw [hnT]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j', |Tφ j - Tφ j'| ≤ 2 * (ε + r + N) := by
      intro j'
      have h1 := abs_le.1 (hdevφ j)
      have h2 := abs_le.1 (hdevφ j')
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc ∑ j', |Tφ j - Tφ j'| ≤ ∑ _j' : ι, 2 * (ε + r + N) := Finset.sum_le_sum fun j' _ => this j'
      _ = n * (2 * (ε + r + N)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  rw [hxx]
  calc |n * ∑ b, x (j, b) ^ 2 - k| = |n * (∑ b, x (j, b) ^ 2 - Tφ j) + (n * Tφ j - k)| := by ring_nf
    _ ≤ |n * (∑ b, x (j, b) ^ 2 - Tφ j)| + |n * Tφ j - k| := abs_add_le _ _
    _ = n * |∑ b, x (j, b) ^ 2 - Tφ j| + |n * Tφ j - k| := by rw [abs_mul, abs_of_nonneg hn0]
    _ ≤ n * Real.sqrt (2 * k) + n * (2 * (ε + r + N)) := add_le_add (mul_le_mul_of_nonneg_left hd' hn0) hnT'
    _ = n * (Real.sqrt (2 * k) + 2 * (ε + r + N)) := by ring

end Deterministic

/-- The final inequality: with `θ = βc₁/32`, `K ≥ 32M/(βc₁)`, `k ≥ c₁mM/2` and `m` large,
`M(√(2k) + 2(θm + M + mM/K)) ≤ βk`. -/
theorem balance_arith {M m c₁ β K k : ℝ} (hM : 0 < M) (hm : 0 < m) (hc₁ : 0 < c₁) (hβ : 0 < β) (hK : 0 < K)
    (hK' : 32 * M / (β * c₁) ≤ K) (hk : c₁ * m * M / 2 ≤ k)
    (hm1 : 64 * M / (β ^ 2 * c₁) ≤ m) (hm2 : 32 * M / (β * c₁) ≤ m) :
    M * (Real.sqrt (2 * k) + 2 * (β * c₁ / 32 * m + M + m * M / K)) ≤ β * k := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hm1' : 64 * M ≤ m * (β ^ 2 * c₁) := (div_le_iff₀ (by positivity)).1 hm1
  have hm2' : 32 * M ≤ m * (β * c₁) := (div_le_iff₀ (by positivity)).1 hm2
  have hK'' : 32 * M ≤ K * (β * c₁) := (div_le_iff₀ (by positivity)).1 hK'
  -- `β²k ≥ 32 M²`
  have hβk : 32 * M ^ 2 ≤ β ^ 2 * k := by
    have h1 : β ^ 2 * (c₁ * m * M / 2) ≤ β ^ 2 * k := mul_le_mul_of_nonneg_left hk (by positivity)
    nlinarith
  have hsq : Real.sqrt (2 * k) ≤ β * k / (4 * M) := by
    have h2 : 2 * k ≤ (β * k / (4 * M)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    calc Real.sqrt (2 * k) ≤ Real.sqrt ((β * k / (4 * M)) ^ 2) := Real.sqrt_le_sqrt h2
      _ = β * k / (4 * M) := Real.sqrt_sq (by positivity)
  have t1 : M * Real.sqrt (2 * k) ≤ β * k / 4 := by
    calc M * Real.sqrt (2 * k) ≤ M * (β * k / (4 * M)) := mul_le_mul_of_nonneg_left hsq hM.le
      _ = β * k / 4 := by field_simp
  have hβc : β * c₁ * m * M / 16 ≤ β * k / 8 := by nlinarith
  have t2 : M * (2 * (β * c₁ / 32 * m)) ≤ β * k / 8 := by nlinarith
  have t3 : M * (2 * M) ≤ β * k / 8 := by nlinarith
  have hMK : M / K ≤ β * c₁ / 32 := by
    rw [div_le_iff₀ hK]; linarith
  have t4 : M * (2 * (m * M / K)) ≤ β * k / 8 := by
    have : M * (2 * (m * M / K)) = 2 * m * M * (M / K) := by ring
    rw [this]
    have h5 : 2 * m * M * (M / K) ≤ 2 * m * M * (β * c₁ / 32) :=
      mul_le_mul_of_nonneg_left hMK (by positivity)
    nlinarith
  nlinarith

/-- The final union bound: `exp(−c₁m²) + n · 2exp(−c′m²) ≤ exp(−cm²)` for `c = min(c₁, c′)/2` and
`m ≥ max(1, (1 + 2n)/c)`. -/
theorem exp_tail_arith {c₁ c' c n m : ℝ} (hc : c = min c₁ c' / 2) (hcpos : 0 < c) (hm : 1 ≤ m) (hn : 0 ≤ n)
    (hmn : (1 + 2 * n) / c ≤ m) :
    Real.exp (-c₁ * m ^ 2) + n * (2 * Real.exp (-c' * m ^ 2)) ≤ Real.exp (-c * m ^ 2) := by
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hsq : 0 ≤ m ^ 2 := sq_nonneg m
  have e1 : Real.exp (-c₁ * m ^ 2) ≤ Real.exp (-(2 * c) * m ^ 2) := by
    apply Real.exp_le_exp.2
    have : 2 * c ≤ c₁ := by rw [hc]; linarith [min_le_left c₁ c']
    exact mul_le_mul_of_nonneg_right (by linarith) hsq
  have e2 : Real.exp (-c' * m ^ 2) ≤ Real.exp (-(2 * c) * m ^ 2) := by
    apply Real.exp_le_exp.2
    have : 2 * c ≤ c' := by rw [hc]; linarith [min_le_right c₁ c']
    exact mul_le_mul_of_nonneg_right (by linarith) hsq
  have e3 : 1 + 2 * n ≤ Real.exp (c * m ^ 2) := by
    have h1 : 1 + 2 * n ≤ c * m := by rw [div_le_iff₀ hcpos] at hmn; linarith
    have h2 : c * m ≤ c * m ^ 2 := mul_le_mul_of_nonneg_left hm2 hcpos.le
    linarith [Real.add_one_le_exp (c * m ^ 2)]
  have e4 : Real.exp (-c * m ^ 2) = Real.exp (c * m ^ 2) * Real.exp (-(2 * c) * m ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e4]
  set X := Real.exp (-(2 * c) * m ^ 2)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  calc Real.exp (-c₁ * m ^ 2) + n * (2 * Real.exp (-c' * m ^ 2)) ≤ X + n * (2 * X) := by
        have := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ 2 * n)
        nlinarith
    _ = (1 + 2 * n) * X := by ring
    _ ≤ Real.exp (c * m ^ 2) * X := mul_le_mul_of_nonneg_right e3 hX

end SiteBalance

open SiteBalance in
/-- **H6b, early-start form** (`HESS:propSL` both halves + `HESS:lemA2`; H5's probe headline
`P_H5_edge_count_lower` as the hypothesis `hH5`): except with probability `≤ exp(−c₂ m²)`, every subspace `V` of
codimension `≤ M` contains a nonzero `x` with `x·A x ≥ (𝖾 − δ)|x|²` whose site shares `|P_j x|²/|x|²` all lie in
`M⁻¹[1 − β, 1 + β]`. -/
theorem P_H6_balanced_vector_whp_of
    (hH5 : ∀ (M : ℕ) (_hM : 3 ≤ M) {σ t δ : ℝ} (_hσ : 0 < σ) (_ht : 0 < t) (_hδ : 0 < δ),
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        c₁ ≤ (stdCoord (Fin M × Fin m × Fin m)).real
          {ζ | c₁ * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ)})
    (M : ℕ) (hM : 3 ≤ M) {σ t δ β : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hδ : 0 < δ)
    (hβ : 0 < β) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule ℝ (Fin M × Fin m → ℝ),
      m * M ≤ Module.finrank ℝ V + M →
      (stdCoord (Fin M × Fin m × Fin m)).real
          {ζ | ¬ ∃ x ∈ V, x ≠ 0 ∧
            (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x) ∧
            ∀ j : Fin M, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ β * (x ⬝ᵥ x)}
        ≤ Real.exp (-c₂ * m ^ 2) := by
  obtain ⟨c₁, hc₁, m₁, hm₁⟩ := P_H6_edge_count_whp_of hH5 M hM hσ ht (half_pos hδ)
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  set θ : ℝ := β * c₁ / 32 with hθ
  have hθpos : 0 < θ := by positivity
  set K : ℕ := ⌈32 * (M : ℝ) / (β * c₁)⌉₊ + 1 with hKdef
  have hKpos : 0 < K := Nat.succ_pos _
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hK' : 32 * (M : ℝ) / (β * c₁) ≤ K := by
    have := Nat.le_ceil (32 * (M : ℝ) / (β * c₁))
    rw [hKdef]; push_cast; linarith
  set w : ℝ := δ / (2 * K) with hwdef
  have hwpos : 0 < w := by positivity
  set e := edgeFn M t (σ ^ 2) with he
  set a : Fin K → ℝ := fun r => e - δ + r * w with ha
  have ha_lo : ∀ r, e - δ ≤ a r := fun r => by
    have : (0 : ℝ) ≤ r * w := by positivity
    simp only [ha]; linarith
  have ha_hi : ∀ r : Fin K, a r ≤ e - δ / 2 := fun r => by
    have hr : (r : ℝ) + 1 ≤ K := by exact_mod_cast r.2
    have hKw : (K : ℝ) * w = δ / 2 := by rw [hwdef]; field_simp
    have : (r : ℝ) * w ≤ K * w - w := by nlinarith
    simp only [ha]; linarith
  set c' : ℝ := θ ^ 2 * w ^ 2 / (4 * σ ^ 2) with hc'
  have hc'pos : 0 < c' := by positivity
  set c : ℝ := min c₁ c' / 2 with hc
  have hcpos : 0 < c := by
    have : 0 < min c₁ c' := lt_min hc₁ hc'pos
    positivity
  refine ⟨c, hcpos, max m₁ (max ⌈2 / c₁⌉₊ (max ⌈64 * (M : ℝ) / (β ^ 2 * c₁)⌉₊
    (max ⌈32 * (M : ℝ) / (β * c₁)⌉₊ (max ⌈(1 + 2 * (K : ℝ) * M) / c⌉₊ 1)))), ?_⟩
  intro m hm V hV
  have hm₁' : m₁ ≤ m := le_of_max_le_left hm
  have hmA : ⌈2 / c₁⌉₊ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_right hm)
  have hmB : ⌈64 * (M : ℝ) / (β ^ 2 * c₁)⌉₊ ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hm))
  have hmC : ⌈32 * (M : ℝ) / (β * c₁)⌉₊ ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_of_max_le_right hm)))
  have hmD : ⌈(1 + 2 * (K : ℝ) * M) / c⌉₊ ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_right hm))))
  have hmE : 1 ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_right hm))))
  have hmpos : 0 < m := hmE
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hmE
  have hmA' : 2 / c₁ ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hmA)
  have hmB' : 64 * (M : ℝ) / (β ^ 2 * c₁) ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hmB)
  have hmC' : 32 * (M : ℝ) / (β * c₁) ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hmC)
  have hmD' : (1 + 2 * (K : ℝ) * M) / c ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hmD)
  have := SpectralPoint.isProbabilityMeasure_stdCoord (Fin M × Fin m × Fin m)
  set μ := stdCoord (Fin M × Fin m × Fin m) with hμ
  -- the bad events
  set B₀ : Set (Fin M × Fin m × Fin m → ℝ) := {ζ |
    (edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (e - δ / 2) : ℝ) < c₁ * (m * M)} with hB₀def
  set B : Fin K × Fin M → Set (Fin M × Fin m × Fin m → ℝ) := fun p => {ζ |
    θ * m < |modelTr m M σ t (cutoff (a p.1) w) p.2 ζ -
      ∫ ζ', modelTr m M σ t (cutoff (a p.1) w) p.2 ζ' ∂μ|} with hBdef
  have hB₀ : μ.real B₀ ≤ Real.exp (-c₁ * m ^ 2) := by
    refine hm₁ m hm₁' ⊤ ?_
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    rw [Nat.mul_comm]; omega
  have hB : ∀ p, μ.real (B p) ≤ 2 * Real.exp (-c' * m ^ 2) := by
    intro p
    have h := modelTr_dev_le (M := M) hmpos σ t (cutoff_lip (a := a p.1) hwpos) p.2
      (u := θ * m) (by positivity)
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [hc']
    field_simp
    ring
  -- the inclusion
  have hsub : {ζ : Fin M × Fin m × Fin m → ℝ | ¬ ∃ x ∈ V, x ≠ 0 ∧
      (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x) ∧
      ∀ j : Fin M, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ β * (x ⬝ᵥ x)} ⊆
      B₀ ∪ ⋃ p ∈ (Finset.univ : Finset (Fin K × Fin M)), B p := by
    intro ζ hζ
    by_contra hcon
    have h0 : ζ ∉ B₀ := fun h => hcon (Or.inl h)
    have h1 : ∀ p, ζ ∉ B p := fun p h => hcon (Or.inr (Set.mem_iUnion₂.2 ⟨p, Finset.mem_univ p, h⟩))
    apply hζ
    have hA := blockA_goeBlocks_isHermitian (m := m) (M := M) σ t ζ
    have hcount : c₁ * (m * M) ≤ (edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (e - δ / 2) : ℝ) :=
      not_lt.1 h0
    obtain ⟨r, hr⟩ := exists_sparse_window hA.eigenvalues (e - δ) hwpos hKpos
    have hdev : ∀ j, |siteTr hA.eigenvectorBasis hA.eigenvalues (cutoff (a r) w) j -
        ∫ ζ', modelTr m M σ t (cutoff (a r) w) ⟨0, hM0⟩ ζ' ∂μ| ≤ θ * m := by
      intro j
      have h' : ¬ (θ * m < |modelTr m M σ t (cutoff (a r) w) j ζ -
          ∫ ζ', modelTr m M σ t (cutoff (a r) w) j ζ' ∂μ|) := h1 (r, j)
      have h := not_lt.1 h'
      rw [integral_modelTr_eq σ t (cutoff_lip hwpos) hM0 j] at h
      exact h
    have hwin : ((Finset.univ.filter fun i => a r ≤ hA.eigenvalues i ∧ hA.eigenvalues i < a r + w).card : ℝ)
        ≤ m * M / K := by
      rw [le_div_iff₀ hKR]
      have h := (Nat.cast_le (α := ℝ)).2 hr
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
      push_cast at h
      simp only [ha]
      linarith
    have hV' : Fintype.card (Fin M × Fin m) ≤ Module.finrank ℝ V + M := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]; exact hV
    obtain ⟨x, hxV, k, hkI, hxx, hform, hbal⟩ := exists_balanced_of_dev hA V hV' hwpos hdev hwin
    -- the spectral count
    have hI : c₁ * (m * M) ≤ ((Finset.univ.filter fun i => a r ≤ hA.eigenvalues i).card : ℝ) := by
      have h1 := edgeCountOn_top_le_card (isEig_eigenvectorBasis hA) (e - δ / 2)
      have h2 : (Finset.univ.filter fun i => e - δ / 2 ≤ hA.eigenvalues i) ⊆
          (Finset.univ.filter fun i => a r ≤ hA.eigenvalues i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        linarith [ha_hi r]
      have h3 := Finset.card_le_card h2
      have h4 : (edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (e - δ / 2) : ℝ) ≤
          ((Finset.univ.filter fun i => a r ≤ hA.eigenvalues i).card : ℝ) := by
        exact_mod_cast h1.trans h3
      linarith
    have hkI' : ((Finset.univ.filter fun i => a r ≤ hA.eigenvalues i).card : ℝ) ≤ k + M := by
      exact_mod_cast hkI
    have hk : c₁ * m * M / 2 ≤ (k : ℝ) := by
      have h2c : 2 ≤ c₁ * m := by rw [div_le_iff₀ hc₁] at hmA'; linarith
      nlinarith
    have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    refine ⟨x, hxV, ?_, ?_, ?_⟩
    · intro hx0
      rw [hx0] at hxx
      simp at hxx
      linarith
    · have hxx0 : 0 ≤ x ⬝ᵥ x := by rw [hxx]; exact hkpos.le
      calc (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ a r * (x ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right (ha_lo r) hxx0
        _ ≤ _ := hform
    · intro j
      have h := hbal j
      rw [Fintype.card_fin] at h
      refine h.trans ?_
      rw [hxx]
      exact balance_arith hMR (by positivity) hc₁ hβ hKR hK' hk hmB' hmC'
  -- the probability
  calc μ.real {ζ | ¬ ∃ x ∈ V, x ≠ 0 ∧
        (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x) ∧
        ∀ j : Fin M, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ β * (x ⬝ᵥ x)}
      ≤ μ.real (B₀ ∪ ⋃ p ∈ (Finset.univ : Finset (Fin K × Fin M)), B p) := measureReal_mono hsub
    _ ≤ μ.real B₀ + μ.real (⋃ p ∈ (Finset.univ : Finset (Fin K × Fin M)), B p) := measureReal_union_le _ _
    _ ≤ Real.exp (-c₁ * m ^ 2) + ∑ p : Fin K × Fin M, μ.real (B p) :=
        add_le_add hB₀ (measureReal_biUnion_finset_le _ _)
    _ ≤ Real.exp (-c₁ * m ^ 2) + ∑ _p : Fin K × Fin M, 2 * Real.exp (-c' * m ^ 2) :=
        add_le_add le_rfl (Finset.sum_le_sum fun p _ => hB p)
    _ ≤ Real.exp (-c * m ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact exp_tail_arith hc hcpos hmR (by positivity) (by rwa [mul_assoc] at hmD')

/-- **H6b headline** (`HESS:propSL` both halves + `HESS:lemA2`; ruling LS18, statement verbatim), unconditional: the
early-start form `P_H6_balanced_vector_whp_of` with the landed H5 headline `P_H5_edge_count_lower` plugged in. -/
theorem P_H6_balanced_vector_whp (M : ℕ) (hM : 3 ≤ M) {σ t δ β : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hδ : 0 < δ)
    (hβ : 0 < β) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule ℝ (Fin M × Fin m → ℝ),
      m * M ≤ Module.finrank ℝ V + M →
      (stdCoord (Fin M × Fin m × Fin m)).real
          {ζ | ¬ ∃ x ∈ V, x ≠ 0 ∧
            (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x) ∧
            ∀ j : Fin M, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ β * (x ⬝ᵥ x)}
        ≤ Real.exp (-c₂ * m ^ 2) :=
  P_H6_balanced_vector_whp_of P_H5_edge_count_lower M hM hσ ht hδ hβ

end LFPPSmallDisorder
