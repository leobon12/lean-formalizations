import ConformalDimension.Radial.DecayGauss

/-!
# Lemma B3.8, pathwise part: many short durations force large unit-cell advances

Let `u : ℝ → ℝ` be strictly increasing with `u (t x) = x` and `u 0 = 0` (the clock `u` and its inverse `t` of a good
environment). Let `J_i = (α_i, α_i + ℓ_i]` (`i ∈ S`) be disjoint, inside `[0, U]`, `ℓ_i > 0`, each with physical
duration `t(α_i + ℓ_i) − t(α_i) < D`, and `t(U) ≤ K` (`K ∈ ℕ`). With `N = ⌊D⌋₊ + 2` and the unit-cell advances
`Z_k = u(k+1) − u(k)`:

  `λ^{|S|} exp(θ Σ_i (ℓ_i/N)²) ≤ ∏_{k<K} (1 + λ e^{θ Z_k²})`   (`0 < λ ≤ 1`, `θ ≥ 0`).

Proof (blueprint B3.8, with the counting of nondecreasing assignments replaced by this product inequality): the physical
image of `J_i` lies in the `N` cells `k₀ ≤ k < k₀ + N`, `k₀ = ⌊t(α_i)⌋₊`; the pieces `J_i ∩ (u(k), u(k+1)]` add up to
`ℓ_i`, so one cell `k_i` carries `≥ ℓ_i/N`; disjointness gives `Σ_{i : k_i = k} ℓ_i/N ≤ Z_k`; the factors of the chosen
cells give `λ^{#cells} e^{θ Σ_k (Σ_{k_i = k} ℓ_i/N)²}` and `(Σ x_i)² ≥ Σ x_i²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

/-- **Lemma B3.8, pathwise part.** -/
theorem pow_mul_exp_le_prod_cells {u t : ℝ → ℝ} (hu : StrictMono u) (hut : ∀ x, u (t x) = x) (hu0 : u 0 = 0)
    {ι : Type*} (S : Finset ι) (α ℓ : ι → ℝ) {D U : ℝ} {K : ℕ}
    (hℓ : ∀ i ∈ S, 0 < ℓ i) (hα : ∀ i ∈ S, 0 ≤ α i) (hU : ∀ i ∈ S, α i + ℓ i ≤ U)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i + ℓ i ≤ α j ∨ α j + ℓ j ≤ α i)
    (hshort : ∀ i ∈ S, t (α i + ℓ i) - t (α i) < D) (hK : t U ≤ K)
    {lam θ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hθ : 0 ≤ θ) :
    lam ^ S.card * Real.exp (θ * ∑ i ∈ S, (ℓ i / ((⌊D⌋₊ : ℝ) + 2)) ^ 2) ≤
      ∏ k ∈ Finset.range K, (1 + lam * Real.exp (θ * (u ((k : ℝ) + 1) - u k) ^ 2)) := by
  classical
  set N : ℕ := ⌊D⌋₊ + 2 with hNdef
  have hNpos : (0 : ℝ) < N := by positivity
  have hNcast : ((⌊D⌋₊ : ℝ) + 2) = (N : ℝ) := by rw [hNdef]; push_cast; ring
  rw [hNcast]
  -- cells and pieces
  set C : ℕ → Set ℝ := fun k => Ioc (u k) (u ((k : ℝ) + 1)) with hCdef
  set J : ι → Set ℝ := fun i => Ioc (α i) (α i + ℓ i) with hJdef
  set adv : ι → ℕ → ℝ := fun i k => (volume (J i ∩ C k)).toReal with hadvdef
  have hadv0 : ∀ i k, 0 ≤ adv i k := fun i k => ENNReal.toReal_nonneg
  have hmonoN : Monotone fun k : ℕ => u k := hu.monotone.comp fun a b h => by exact_mod_cast h
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    have h := hmonoN.pairwise_disjoint_on_Ioc_succ
    intro i j hij
    have := h hij
    simpa [Function.onFun, hCdef, Order.succ_eq_add_one] using this
  have hJfin : ∀ i k, volume (J i ∩ C k) ≠ ∞ := fun i k =>
    ne_top_of_le_ne_top (by rw [hJdef]; simp [Real.volume_Ioc]) (measure_mono inter_subset_left)
  -- (1) the pieces of `J i` in the cells `k₀ ≤ k < k₀ + N` add up to `ℓ i`
  have hsum : ∀ i ∈ S, ∑ k ∈ Finset.Ico ⌊t (α i)⌋₊ (⌊t (α i)⌋₊ + N), adv i k = ℓ i := by
    intro i hi
    set k₀ := ⌊t (α i)⌋₊
    have ht0 : 0 ≤ t (α i) := by rw [← hu.le_iff_le, hut, hu0]; exact hα i hi
    have hlow : u k₀ ≤ α i := by
      conv_rhs => rw [← hut (α i)]
      exact hu.monotone (Nat.floor_le ht0)
    have hhigh : α i + ℓ i ≤ u ((k₀ + N : ℕ) : ℝ) := by
      conv_lhs => rw [← hut (α i + ℓ i)]
      refine hu.monotone ?_
      have h1 := hshort i hi
      have h2 : t (α i) < k₀ + 1 := Nat.lt_floor_add_one _
      have h3 : D < ⌊D⌋₊ + 1 := Nat.lt_floor_add_one D
      rw [hNdef]; push_cast
      linarith
    have hunion : ⋃ k ∈ Finset.Ico k₀ (k₀ + N), C k = Ioc (u k₀) (u ((k₀ + N : ℕ) : ℝ)) := by
      have h := hmonoN.biUnion_Ico_Ioc_map_succ k₀ (k₀ + N)
      simp only [Order.succ_eq_add_one, Set.mem_Ico] at h
      simp only [hCdef, Finset.mem_Ico]
      rw [← h]
      push_cast
      rfl
    have hsub : J i ⊆ Ioc (u k₀) (u ((k₀ + N : ℕ) : ℝ)) := fun x hx => ⟨lt_of_le_of_lt hlow hx.1, hx.2.trans hhigh⟩
    have hvol : volume (J i) = ∑ k ∈ Finset.Ico k₀ (k₀ + N), volume (J i ∩ C k) := by
      rw [← measure_biUnion_finset (fun k _ l _ hkl => (hCdisj hkl).mono inter_subset_right inter_subset_right)
        (fun k _ => measurableSet_Ioc.inter measurableSet_Ioc), ← inter_iUnion₂]
      congr 1
      rw [hunion]
      exact (inter_eq_left.2 hsub).symm
    have hℓv : volume (J i) = ENNReal.ofReal (ℓ i) := by rw [hJdef]; simp [Real.volume_Ioc]
    rw [hℓv] at hvol
    have := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_ofReal (hℓ i hi).le, ENNReal.toReal_sum fun k _ => hJfin i k] at this
    exact this.symm
  -- (2) pigeonhole: one cell carries `ℓ i / N`
  have hex : ∀ i ∈ S, ∃ k ∈ Finset.Ico ⌊t (α i)⌋₊ (⌊t (α i)⌋₊ + N), ℓ i / N ≤ adv i k := fun i hi => by
    have hne : (Finset.Ico ⌊t (α i)⌋₊ (⌊t (α i)⌋₊ + N)).Nonempty := Finset.nonempty_Ico.2 (by omega)
    refine Finset.exists_le_of_sum_le hne ?_
    rw [hsum i hi, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]
    field_simp
    exact le_rfl
  choose! kk _ hkk using hex
  -- (3) the chosen cells lie below `K`
  have hUK : U ≤ u K := by
    conv_lhs => rw [← hut U]
    exact hu.monotone hK
  have hkkK : ∀ i ∈ S, kk i < K := fun i hi => by
    have hpos : 0 < adv i (kk i) := lt_of_lt_of_le (div_pos (hℓ i hi) hNpos) (hkk i hi)
    have hne : volume (J i ∩ C (kk i)) ≠ 0 := by
      intro h0
      simp only [hadvdef, h0, ENNReal.toReal_zero, lt_irrefl] at hpos
    obtain ⟨x, hxJ, hxC⟩ := nonempty_of_measure_ne_zero hne
    have h1 : u (kk i) < u K := by
      have := hxC.1; have := hxJ.2; have := hU i hi; linarith
    exact_mod_cast hu.lt_iff_lt.1 h1
  -- (4) disjointness: the pieces in one cell add up to at most its advance
  have hcell : ∀ k : ℕ, ∑ i ∈ S, adv i k ≤ u ((k : ℝ) + 1) - u k := by
    intro k
    have hJdisj : PairwiseDisjoint (↑S) fun i => J i ∩ C k := by
      intro i hi j hj hij
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      rcases hdisj i hi j hj hij with h | h
      · have := hx.2; have := hx'.1; linarith
      · have := hx.1; have := hx'.2; linarith
    have hle : volume (⋃ i ∈ S, J i ∩ C k) ≤ volume (C k) := measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)
    rw [measure_biUnion_finset hJdisj (fun i _ => measurableSet_Ioc.inter measurableSet_Ioc)] at hle
    have hCk : volume (C k) = ENNReal.ofReal (u ((k : ℝ) + 1) - u k) := by rw [hCdef]; simp [Real.volume_Ioc]
    rw [hCk] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_sum fun i _ => hJfin i k,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hu.monotone (by linarith)))] at this
    exact this
  -- (5) the product inequality
  set img := S.image kk
  have himg : img ⊆ Finset.range K := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (hkkK i hi)
  set Z : ℕ → ℝ := fun k => u ((k : ℝ) + 1) - u k with hZdef
  set R : ℕ → ℝ := fun k => ∑ i ∈ S with kk i = k, ℓ i / N with hRdef
  have hR0 : ∀ k, 0 ≤ R k := fun k => Finset.sum_nonneg fun i hi =>
    div_nonneg (hℓ i (Finset.mem_filter.1 hi).1).le hNpos.le
  have hRZ : ∀ k, R k ≤ Z k := fun k => by
    calc R k ≤ ∑ i ∈ S with kk i = k, adv i k := Finset.sum_le_sum fun i hi => by
          obtain ⟨hiS, hik⟩ := Finset.mem_filter.1 hi
          rw [← hik]; exact hkk i hiS
      _ ≤ ∑ i ∈ S, adv i k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => hadv0 i k
      _ ≤ Z k := hcell k
  have hsq : ∑ i ∈ S, (ℓ i / N) ^ 2 ≤ ∑ k ∈ img, R k ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := img) (g := kk)
      (fun i hi => Finset.mem_image_of_mem kk hi) (fun i => (ℓ i / N) ^ 2)]
    refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i hi =>
      div_nonneg (hℓ i (Finset.mem_filter.1 hi).1).le hNpos.le
  have hcard : lam ^ S.card ≤ lam ^ img.card := pow_le_pow_of_le_one hlam0.le hlam1 Finset.card_image_le
  calc lam ^ S.card * Real.exp (θ * ∑ i ∈ S, (ℓ i / N) ^ 2)
      ≤ lam ^ img.card * Real.exp (θ * ∑ k ∈ img, R k ^ 2) := by
        gcongr
    _ = ∏ k ∈ img, (lam * Real.exp (θ * R k ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ k ∈ img, (1 + lam * Real.exp (θ * Z k ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        have h1 : R k ^ 2 ≤ Z k ^ 2 := pow_le_pow_left₀ (hR0 k) (hRZ k) 2
        have h2 : Real.exp (θ * R k ^ 2) ≤ Real.exp (θ * Z k ^ 2) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hθ)
        nlinarith [Real.exp_pos (θ * Z k ^ 2)]
    _ ≤ ∏ k ∈ Finset.range K, (1 + lam * Real.exp (θ * Z k ^ 2)) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ himg (fun k _ => by positivity)
          fun k _ _ => le_add_of_nonneg_right (by positivity)

end ConformalDimension.Radial
