import ConformalDimension.Radial.PB10Count

/-!
# Proposition B9.1 (a): configurations of high cells (packet PB10)

Blueprint B §B9 (a), the covering and counting part. A **configuration** is a level function `μ : Fin n → ℕ` on the
cells `I_k = [v₀ + kℓ, v₀ + (k+1)ℓ]` (`μ_k = 0`: cell not selected); the selected cells `cfgSupp μ` carry the heights
`A_k = a₀ ℓ μ_k` (`cfgA`). The configuration is **admissible** (`CfgAdm`) when the buffered cells `I_k ± A_k` are
pairwise separated and the total mass is `Σ μ_k ≥ m₀` (this gives the range hypothesis of Lemma B8.1).

* `exists_cfg`: if at least `δn/2` of the indices `1 ≤ j ≤ n` have a now part above `e^{εℓ}/2`, there is an admissible
  configuration (levels `≤ mMax`) all of whose selected cells contain a point with `g > e^{A_k}` (witness lemma, Vitali
  selection of the witness balls, `μ_k = ⌊H_j/(a₀ℓ)⌋`);
* `sum_cfg_le`: `Σ_{admissible μ} C^{#supp μ} e^{−β Σμ} ≤ e^{−β' m₀} (1 + C)^n` when `β − β' ≥ log 2`, `β' ≥ 0`
  (Chernoff bound for the mass constraint and the product formula `Σ_μ ∏_k f(μ_k) = ∏_k Σ_m f(m)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB10

/-! ### Configurations -/

/-- Extension of a configuration on `Fin n` to `ℕ` (zero outside `[0, n)`). -/
def cfgExt {n : ℕ} (μ : Fin n → ℕ) (k : ℕ) : ℕ := if h : k < n then μ ⟨k, h⟩ else 0

/-- The selected cells `{k < n : μ_k > 0}`. -/
def cfgSupp {n : ℕ} (μ : Fin n → ℕ) : Finset ℕ :=
  (Finset.univ.filter fun k : Fin n => 0 < μ k).map Fin.valEmbedding

/-- The heights `A_k = a₀ ℓ μ_k`. -/
def cfgA (a₀ ℓ : ℝ) {n : ℕ} (μ : Fin n → ℕ) (k : ℕ) : ℝ := a₀ * ℓ * cfgExt μ k

/-- **Admissible configuration**: the buffered cells `[v₀ + kℓ − A_k, v₀ + (k+1)ℓ + A_k]` are pairwise separated
and the mass is at least `m₀`. -/
def CfgAdm (a₀ ℓ v₀ m₀ : ℝ) {n : ℕ} (μ : Fin n → ℕ) : Prop :=
  (∀ i ∈ cfgSupp μ, ∀ j ∈ cfgSupp μ, i ≠ j →
      v₀ + ((i : ℝ) + 1) * ℓ + cfgA a₀ ℓ μ i ≤ v₀ + (j : ℝ) * ℓ - cfgA a₀ ℓ μ j ∨
      v₀ + ((j : ℝ) + 1) * ℓ + cfgA a₀ ℓ μ j ≤ v₀ + (i : ℝ) * ℓ - cfgA a₀ ℓ μ i) ∧
    m₀ ≤ ∑ k, (μ k : ℝ)

theorem cfgExt_val {n : ℕ} (μ : Fin n → ℕ) (k : Fin n) : cfgExt μ k = μ k := by
  simp [cfgExt, k.2]

theorem mem_cfgSupp {n : ℕ} {μ : Fin n → ℕ} {i : ℕ} :
    i ∈ cfgSupp μ ↔ ∃ h : i < n, 0 < μ ⟨i, h⟩ := by
  constructor
  · intro hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    exact ⟨k.2, (Finset.mem_filter.1 hk).2⟩
  · rintro ⟨h, hpos⟩
    exact Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩, rfl⟩

theorem card_cfgSupp {n : ℕ} (μ : Fin n → ℕ) :
    (cfgSupp μ).card = (Finset.univ.filter fun k : Fin n => 0 < μ k).card := Finset.card_map _

theorem cfgSupp_subset_range {n : ℕ} (μ : Fin n → ℕ) : cfgSupp μ ⊆ Finset.range n := fun _ hi =>
  Finset.mem_range.2 (mem_cfgSupp.1 hi).1

/-- `Σ_{k ∈ supp} A_k = a₀ ℓ Σ_k μ_k`. -/
theorem sum_cfgA {n : ℕ} (μ : Fin n → ℕ) (a₀ ℓ : ℝ) :
    ∑ i ∈ cfgSupp μ, cfgA a₀ ℓ μ i = a₀ * ℓ * ∑ k, (μ k : ℝ) := by
  rw [cfgSupp, Finset.sum_map, Finset.mul_sum]
  simp only [Fin.valEmbedding_apply, cfgA, cfgExt_val]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rfl
  · simp [Nat.eq_zero_of_not_pos h]

/-! ### The sum over admissible configurations -/

/-- `Σ_{m < N} f(m) ≤ 1 + C` for `f(0) = 1`, `f(m) = C e^{−λm}` (`λ ≥ log 2`). -/
theorem sum_range_level_le {N : ℕ} {C lam : ℝ} (hC : 0 ≤ C) (hlam : Real.log 2 ≤ lam) :
    ∑ m ∈ Finset.range N, (if 0 < m then C else 1) * Real.exp (-(lam * m)) ≤ 1 + C := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp; linarith
  have hhalf : ∀ m : ℕ, Real.exp (-(lam * m)) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    rw [show -(lam * m) = m * (-lam) by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.2 (by linarith)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  simp only [lt_irrefl, ↓reduceIte, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have h1 : ∑ m ∈ Finset.Ico 1 N, (if 0 < m then C else 1) * Real.exp (-(lam * m)) ≤
      ∑ m ∈ Finset.Ico 1 N, C * (1 / 2 : ℝ) ^ m := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 0 < m := (Finset.mem_Ico.1 hm).1
    simp only [hm1, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hhalf m) hC
  have h2 : ∑ m ∈ Finset.Ico 1 N, C * (1 / 2 : ℝ) ^ m ≤ C := by
    rw [← Finset.mul_sum]
    have := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 1) (n := N) (by norm_num) (by norm_num)
    have h3 : (1 / 2 : ℝ) ^ 1 / (1 - 1 / 2) = 1 := by norm_num
    rw [h3] at this
    calc C * ∑ m ∈ Finset.Ico 1 N, (1 / 2 : ℝ) ^ m ≤ C * 1 := mul_le_mul_of_nonneg_left this hC
      _ = C := mul_one C
  linarith

/-- **Sum over admissible configurations** (Chernoff bound for the mass constraint): for `C ≥ 0`, `β' ≥ 0`,
`β − β' ≥ log 2`, `Σ_{μ : Σμ ≥ m₀} C^{#supp μ} e^{−βΣμ} ≤ e^{−β'm₀}(1 + C)^n` (levels `< N`). -/
theorem sum_cfg_le {n N : ℕ} {C β β' m₀ : ℝ} (hC : 0 ≤ C) (hβ' : 0 ≤ β') (hlam : Real.log 2 ≤ β - β') :
    ∑ μ ∈ (Fintype.piFinset fun _ : Fin n => Finset.range N).filter (fun μ => m₀ ≤ ∑ k, (μ k : ℝ)),
        C ^ (Finset.univ.filter fun k => 0 < μ k).card * Real.exp (-(β * ∑ k, (μ k : ℝ))) ≤
      Real.exp (-(β' * m₀)) * (1 + C) ^ n := by
  classical
  set lam := β - β' with hlamdef
  set f : ℕ → ℝ := fun m => (if 0 < m then C else 1) * Real.exp (-(lam * m)) with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => mul_nonneg (by split_ifs <;> linarith) (Real.exp_pos _).le
  have hterm : ∀ μ : Fin n → ℕ, m₀ ≤ ∑ k, (μ k : ℝ) →
      C ^ (Finset.univ.filter fun k => 0 < μ k).card * Real.exp (-(β * ∑ k, (μ k : ℝ))) ≤
        Real.exp (-(β' * m₀)) * ∏ k, f (μ k) := by
    intro μ hμ
    have hprod : ∏ k, f (μ k) =
        C ^ (Finset.univ.filter fun k => 0 < μ k).card * Real.exp (-(lam * ∑ k, (μ k : ℝ))) := by
      rw [hf, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, ← Real.exp_sum]
      congr 2
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hprod]
    have hsplit : Real.exp (-(β * ∑ k, (μ k : ℝ))) =
        Real.exp (-(β' * ∑ k, (μ k : ℝ))) * Real.exp (-(lam * ∑ k, (μ k : ℝ))) := by
      rw [← Real.exp_add]; congr 1; rw [hlamdef]; ring
    rw [hsplit]
    have h1 : Real.exp (-(β' * ∑ k, (μ k : ℝ))) ≤ Real.exp (-(β' * m₀)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hCp : 0 ≤ C ^ (Finset.univ.filter fun k => 0 < μ k).card := pow_nonneg hC _
    calc C ^ (Finset.univ.filter fun k => 0 < μ k).card *
          (Real.exp (-(β' * ∑ k, (μ k : ℝ))) * Real.exp (-(lam * ∑ k, (μ k : ℝ))))
        ≤ C ^ (Finset.univ.filter fun k => 0 < μ k).card *
          (Real.exp (-(β' * m₀)) * Real.exp (-(lam * ∑ k, (μ k : ℝ)))) := by gcongr
      _ = _ := by ring
  calc ∑ μ ∈ (Fintype.piFinset fun _ : Fin n => Finset.range N).filter (fun μ => m₀ ≤ ∑ k, (μ k : ℝ)),
        C ^ (Finset.univ.filter fun k => 0 < μ k).card * Real.exp (-(β * ∑ k, (μ k : ℝ)))
      ≤ ∑ μ ∈ (Fintype.piFinset fun _ : Fin n => Finset.range N).filter (fun μ => m₀ ≤ ∑ k, (μ k : ℝ)),
          Real.exp (-(β' * m₀)) * ∏ k, f (μ k) :=
        Finset.sum_le_sum fun μ hμ => hterm μ (Finset.mem_filter.1 hμ).2
    _ ≤ ∑ μ ∈ Fintype.piFinset fun _ : Fin n => Finset.range N, Real.exp (-(β' * m₀)) * ∏ k, f (μ k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun μ _ _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun k _ => hf0 _)
    _ = Real.exp (-(β' * m₀)) * ∏ _k : Fin n, ∑ m ∈ Finset.range N, f m := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum (t := fun _ : Fin n => Finset.range N) (f := fun _ m => f m)]
    _ ≤ Real.exp (-(β' * m₀)) * (1 + C) ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc ∏ _k : Fin n, ∑ m ∈ Finset.range N, f m ≤ ∏ _k : Fin n, (1 + C) :=
              Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun m _ => hf0 m)
                fun k _ => sum_range_level_le hC hlam
          _ = (1 + C) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Selection of an admissible configuration -/

/-- **Selection of an admissible configuration** (blueprint B §B9 (a), now part: witnesses, Vitali selection,
heights). With `a₀ = ε/4`, `c₅ ≥ max(1, 2/ξ)`, `C₆ = 10/ε + 8c₅`: if at least `δn/2` indices `1 ≤ j ≤ n` have a now
part above `e^{εℓ}/2`, there is a configuration with levels `≤ ⌊2 + 2ξn/ε⌋`, admissible with mass `δn/(εC₆)`, whose
selected cells all contain a point `u` with `g(u) > e^{A_k}`. -/
theorem exists_cfg {ξ ε δ ℓ c₅ : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (hℓ : 0 < ℓ) (hc₅1 : 1 ≤ c₅)
    (hc₅ξ : 2 / ξ ≤ c₅)
    (hsize : ξ * ℓ * Real.exp (ε * ℓ / 2) / (1 - Real.exp (-(ξ / 2 * ℓ))) ≤ Real.exp (ε * ℓ) / 2)
    (g : ℝ → ℝ≥0∞) (v₀ : ℝ) {n : ℕ}
    (hT : δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < nowPart ξ g v₀ (v₀ + j * ℓ)).card : ℝ)) :
    ∃ μ ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (⌊2 + 2 * ξ * n / ε⌋₊ + 1)),
      CfgAdm (ε / 4) ℓ v₀ (δ * n / (ε * (10 / ε + 8 * c₅))) μ ∧
      ∀ i ∈ cfgSupp μ, ∃ u ∈ Icc (v₀ + (i : ℝ) * ℓ) (v₀ + ((i : ℝ) + 1) * ℓ),
        ENNReal.ofReal (Real.exp (cfgA (ε / 4) ℓ μ i)) < g u := by
  classical
  set T := (Finset.Icc 1 n).filter fun j : ℕ =>
    ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < nowPart ξ g v₀ (v₀ + j * ℓ) with hTdef
  have hex : ∀ j ∈ T, ∃ k < j, ∃ w ∈ Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ),
      ENNReal.ofReal (Real.exp (ε * ℓ / 2 + ξ / 2 * ((j - 1 - k : ℕ) : ℝ) * ℓ)) < g w :=
    fun j hj => exists_witness hξ hℓ hsize g v₀ (Finset.mem_filter.1 hj).2
  choose! kw hkw using hex
  have hTn : ∀ j ∈ T, 1 ≤ j ∧ j ≤ n := fun j hj => Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1
  set a₀ := ε / 4 with ha₀
  have ha₀ℓ : 0 < a₀ * ℓ := by positivity
  set H : ℕ → ℝ := fun j => ε * ℓ / 2 + ξ / 2 * ((j - 1 - kw j : ℕ) : ℝ) * ℓ with hH
  set x : ℕ → ℝ := fun j => v₀ + ((kw j : ℝ) + 1 / 2) * ℓ with hx
  set r : ℕ → ℝ := fun j => ℓ / 2 + c₅ * H j with hr
  have hH0 : ∀ j, ε * ℓ / 2 ≤ H j := fun j => by
    have : 0 ≤ ξ / 2 * ((j - 1 - kw j : ℕ) : ℝ) * ℓ := by positivity
    simp only [hH]; linarith
  have hHpos : ∀ j, 0 < H j := fun j => lt_of_lt_of_le (by positivity) (hH0 j)
  have hr0 : ∀ j ∈ T, 0 ≤ r j := fun j _ => by
    have := hHpos j
    simp only [hr]; positivity
  have hpt : ∀ j ∈ T, |v₀ + j * ℓ - x j| ≤ r j := by
    intro j hj
    have hk := (hkw j hj).1
    have hcast : ((j - 1 - kw j : ℕ) : ℝ) = (j : ℝ) - 1 - kw j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have he : v₀ + j * ℓ - x j = ℓ / 2 + ((j - 1 - kw j : ℕ) : ℝ) * ℓ := by
      simp only [hx]; rw [hcast]; ring
    have hnn : 0 ≤ ((j - 1 - kw j : ℕ) : ℝ) * ℓ := by positivity
    rw [he, abs_of_nonneg (by positivity)]
    have h2 : ξ / 2 * ((j - 1 - kw j : ℕ) : ℝ) * ℓ ≤ H j := by
      have : 0 < ε * ℓ / 2 := by positivity
      simp only [hH]; linarith
    have h3 : ((j - 1 - kw j : ℕ) : ℝ) * ℓ ≤ c₅ * H j := by
      calc ((j - 1 - kw j : ℕ) : ℝ) * ℓ = 2 / ξ * (ξ / 2 * ((j - 1 - kw j : ℕ) : ℝ) * ℓ) := by
            field_simp
        _ ≤ c₅ * H j := mul_le_mul hc₅ξ h2 (by positivity) (by linarith)
    simp only [hr]
    linarith
  obtain ⟨U, hUT, hsep, hcount⟩ := exists_vitali_count T hℓ v₀ x r hr0 hpt
  have hkwU : ∀ j ∈ U, kw j < n := fun j hj => by
    have := (hkw j (hUT hj)).1
    have := (hTn j (hUT hj)).2
    omega
  have hinj : ∀ j₁ ∈ U, ∀ j₂ ∈ U, kw j₁ = kw j₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ he
    by_contra hne
    have h := hsep j₁ h₁ j₂ h₂ hne
    have hx12 : x j₁ = x j₂ := by simp only [hx, he]
    rw [hx12, sub_self, abs_zero] at h
    have := hr0 j₁ (hUT h₁)
    have := hr0 j₂ (hUT h₂)
    linarith
  -- the levels
  set F : ℕ → ℕ := fun k => ∑ j ∈ U.filter (fun j => kw j = k), ⌊H j / (a₀ * ℓ)⌋₊ with hF
  set μ : Fin n → ℕ := fun k => F k with hμ
  have hF_single : ∀ j ∈ U, F (kw j) = ⌊H j / (a₀ * ℓ)⌋₊ := by
    intro j hj
    simp only [hF]
    rw [Finset.sum_eq_single j]
    · intro j' hj' hne
      exact absurd (hinj j' (Finset.mem_filter.1 hj').1 j hj (Finset.mem_filter.1 hj').2) hne
    · intro hn
      exact (hn (Finset.mem_filter.2 ⟨hj, rfl⟩ : j ∈ U.filter fun j' => kw j' = kw j)).elim
  have hF_zero : ∀ k, (∀ j ∈ U, kw j ≠ k) → F k = 0 := by
    intro k hk
    simp only [hF]
    rw [Finset.sum_eq_zero]
    intro j hj
    exact absurd (Finset.mem_filter.1 hj).2 (hk j (Finset.mem_filter.1 hj).1)
  have hlevel : ∀ j, 2 ≤ H j / (a₀ * ℓ) := fun j => by
    rw [le_div_iff₀ ha₀ℓ, ha₀]
    have := hH0 j
    linarith
  have hlevel_pos : ∀ j, 0 < ⌊H j / (a₀ * ℓ)⌋₊ := fun j => by
    have := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ H j / (a₀ * ℓ) by exact_mod_cast hlevel j)
    omega
  have hA_le : ∀ j, a₀ * ℓ * (⌊H j / (a₀ * ℓ)⌋₊ : ℝ) ≤ H j := fun j => by
    have := Nat.floor_le (div_nonneg (hHpos j).le ha₀ℓ.le)
    calc a₀ * ℓ * (⌊H j / (a₀ * ℓ)⌋₊ : ℝ) ≤ a₀ * ℓ * (H j / (a₀ * ℓ)) :=
          mul_le_mul_of_nonneg_left this ha₀ℓ.le
      _ = H j := mul_div_cancel₀ (H j) ha₀ℓ.ne'
  have hsupp : ∀ i, i ∈ cfgSupp μ ↔ ∃ j ∈ U, kw j = i := by
    intro i
    rw [mem_cfgSupp]
    constructor
    · rintro ⟨hi, hpos⟩
      by_contra hcon
      push Not at hcon
      have : F i = 0 := hF_zero i hcon
      simp only [hμ] at hpos
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨hkwU j hj, ?_⟩
      simp only [hμ]
      rw [hF_single j hj]
      exact hlevel_pos j
  have hcfgA : ∀ j ∈ U, cfgA a₀ ℓ μ (kw j) = a₀ * ℓ * (⌊H j / (a₀ * ℓ)⌋₊ : ℝ) := by
    intro j hj
    simp only [cfgA, cfgExt, hkwU j hj, ↓reduceDIte, hμ]
    rw [hF_single j hj]
  refine ⟨μ, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- levels are bounded
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_cases hk : ∃ j ∈ U, kw j = (k : ℕ)
    · obtain ⟨j, hj, hjk⟩ := hk
      simp only [hμ]
      rw [← hjk, hF_single j hj]
      refine Nat.floor_le_floor ?_
      have hjn := (hTn j (hUT hj)).2
      have hcast : ((j - 1 - kw j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : j - 1 - kw j ≤ n)
      rw [div_le_iff₀ ha₀ℓ]
      simp only [hH, ha₀]
      have : ξ / 2 * ((j - 1 - kw j : ℕ) : ℝ) * ℓ ≤ ξ / 2 * n * ℓ := by gcongr
      have e : (2 + 2 * ξ * n / ε) * (ε / 4 * ℓ) = ε * ℓ / 2 + ξ / 2 * n * ℓ := by field_simp; ring
      linarith
    · push Not at hk
      simp only [hμ]
      rw [hF_zero k hk]
      exact Nat.zero_le _
  · -- separation of the buffered cells
    intro i hi i' hi' hne
    obtain ⟨j, hj, rfl⟩ := (hsupp i).1 hi
    obtain ⟨j', hj', rfl⟩ := (hsupp _).1 hi'
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    have h := hsep j hj j' hj' hjj
    have hA1 : cfgA a₀ ℓ μ (kw j) ≤ c₅ * H j := by
      rw [hcfgA j hj]
      have := hA_le j
      have : H j ≤ c₅ * H j := le_mul_of_one_le_left (hHpos j).le hc₅1
      linarith
    have hA2 : cfgA a₀ ℓ μ (kw j') ≤ c₅ * H j' := by
      rw [hcfgA j' hj']
      have := hA_le j'
      have : H j' ≤ c₅ * H j' := le_mul_of_one_le_left (hHpos j').le hc₅1
      linarith
    simp only [hx, hr] at h
    rcases le_total (kw j : ℝ) (kw j') with hle | hle
    · left
      rw [abs_of_nonpos (by nlinarith)] at h
      nlinarith
    · right
      rw [abs_of_nonneg (by nlinarith)] at h
      nlinarith
  · -- the mass
    have hsumμ : ∑ k, (μ k : ℝ) = ∑ j ∈ U, (⌊H j / (a₀ * ℓ)⌋₊ : ℝ) := by
      simp only [hμ]
      rw [Fin.sum_univ_eq_sum_range (fun k => (F k : ℝ)) n]
      simp only [hF]
      push_cast
      exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_range.2 (hkwU j hj)) _
    rw [hsumμ]
    have hfl : ∀ j ∈ U, 2 * H j / (ε * ℓ) ≤ (⌊H j / (a₀ * ℓ)⌋₊ : ℝ) := by
      intro j _
      have h1 := Nat.sub_one_lt_floor (H j / (a₀ * ℓ))
      have h2 := hlevel j
      have e : H j / (a₀ * ℓ) = 2 * (2 * H j / (ε * ℓ)) := by rw [ha₀]; field_simp; ring
      linarith
    have hC6 : 0 < 10 / ε + 8 * c₅ := by positivity
    have hcnt : δ * n / 2 ≤ (10 / ε + 8 * c₅) / ℓ * ∑ j ∈ U, H j := by
      refine hT.trans (hcount.trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h5 : 5 ≤ 10 * H j / (ε * ℓ) := by
        rw [le_div_iff₀ (by positivity)]; have := hH0 j; linarith
      simp only [hr]
      have e1 : 8 * (ℓ / 2 + c₅ * H j) / ℓ + 1 = 5 + 8 * c₅ * H j / ℓ := by field_simp; ring
      have e2 : (10 / ε + 8 * c₅) / ℓ * H j = 10 * H j / (ε * ℓ) + 8 * c₅ * H j / ℓ := by field_simp
      rw [e1, e2]
      linarith
    calc δ * n / (ε * (10 / ε + 8 * c₅)) = 2 / (ε * ℓ) * (ℓ / (10 / ε + 8 * c₅) * (δ * n / 2)) := by
          field_simp
      _ ≤ 2 / (ε * ℓ) * ∑ j ∈ U, H j := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_mul_eq_mul_div, div_le_iff₀ hC6]
          calc ℓ * (δ * n / 2) ≤ ℓ * ((10 / ε + 8 * c₅) / ℓ * ∑ j ∈ U, H j) :=
                mul_le_mul_of_nonneg_left hcnt hℓ.le
            _ = (∑ j ∈ U, H j) * (10 / ε + 8 * c₅) := by field_simp
      _ = ∑ j ∈ U, 2 * H j / (ε * ℓ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ U, (⌊H j / (a₀ * ℓ)⌋₊ : ℝ) := Finset.sum_le_sum hfl
  · -- the witnesses
    intro i hi
    obtain ⟨j, hj, rfl⟩ := (hsupp i).1 hi
    obtain ⟨-, w, hw, hgw⟩ := hkw j (hUT hj)
    refine ⟨w, Ioc_subset_Icc_self hw, lt_of_le_of_lt ?_ hgw⟩
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [hcfgA j hj]
    exact hA_le j

end ConformalDimension.Radial.PB10
