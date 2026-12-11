import PositiveQMetric.S21.ChainLocalField
import PositiveQMetric.Field.AnnularBlock
import PositiveQMetric.S01.AnnularHolder

/-!
# SV-21.3: the colored block inequality of the chain annuli from Lemma 2.3

With annular chain cores (`s21ChainCore` on `(cbox c (64 r_k) \ obox c (r_k)) ∩ K`), the
σ-algebras of the levels of one residue class `k ≡ cl (mod ℓ)` are restriction σ-algebras
of the field (modulo constants) on Euclidean annuli `ann c (a r_k) (b r_k)` whose radii
`r_k = r₀ 64^{-k}` are separated by the factor `64^{-ℓ}`. Lemma 2.3 of the paper
(`annular_gaussian_block`, landed in `Field/AnnularBlock`) then gives the colored Hölder
block inequality that S15's `capped_envelope_chain_density_intrinsic` (and this packet's
`S21ChainLocalFieldInputs`) assumes, for `[0,∞]`-valued variables
(`blockBound_ennreal`) and every finite set of levels.

* `s21ModColor`: the residue colouring `k ↦ k mod ℓ`;
* `s21_modColor_class`: a colour class is the image of `j ↦ cl + ℓ j`;
* `s21_colored_block_of_annuli`: the block clause, with `ℓ ≥ L(a, b, pH)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The residue colouring `k ↦ k mod ℓ`. -/
def s21ModColor (ℓ : ℕ) (hℓ : 0 < ℓ) (k : ℕ) : Fin ℓ := ⟨k % ℓ, Nat.mod_lt k hℓ⟩

theorem s21_modColor_idx (ℓ : ℕ) (hℓ : 0 < ℓ) (cl : Fin ℓ) (j : ℕ) :
    s21ModColor ℓ hℓ ((cl : ℕ) + ℓ * j) = cl := by
  apply Fin.ext
  simp only [s21ModColor]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt cl.2]

/-- A colour class of the residue colouring is the image of `j ↦ cl + ℓ j`. -/
theorem s21_modColor_class (ℓ : ℕ) (hℓ : 0 < ℓ) (I : Finset ℕ) (cl : Fin ℓ) (N : ℕ)
    (hN : ∀ k ∈ I, k < N) :
    I.filter (fun k => s21ModColor ℓ hℓ k = cl) =
      ((Finset.range N).filter (fun j => (cl : ℕ) + ℓ * j ∈ I)).image
        (fun j => (cl : ℕ) + ℓ * j) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hk, hcol⟩
    have hmod : k % ℓ = cl := congrArg Fin.val hcol
    have hdiv := Nat.mod_add_div k ℓ
    rw [hmod] at hdiv
    refine ⟨k / ℓ, ⟨?_, ?_⟩, hdiv⟩
    · have h1 := hN k hk
      have h2 : k / ℓ ≤ k := Nat.div_le_self k ℓ
      omega
    · rw [hdiv]; exact hk
  · rintro ⟨j, ⟨-, hj⟩, rfl⟩
    exact ⟨hj, s21_modColor_idx ℓ hℓ cl j⟩

/-- A product over a colour class as a padded product over `Fin N`. -/
theorem s21_modColor_prod (ℓ : ℕ) (hℓ : 0 < ℓ) (I : Finset ℕ) (cl : Fin ℓ) (N : ℕ)
    (hN : ∀ k ∈ I, k < N) {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ i ∈ I.filter (fun k => s21ModColor ℓ hℓ k = cl), f i =
      ∏ j : Fin N, (if (cl : ℕ) + ℓ * (j : ℕ) ∈ I then f ((cl : ℕ) + ℓ * (j : ℕ)) else 1) := by
  classical
  have hinj : ∀ j₁ j₂ : ℕ, (cl : ℕ) + ℓ * j₁ = (cl : ℕ) + ℓ * j₂ → j₁ = j₂ := by
    intro j₁ j₂ h
    exact Nat.eq_of_mul_eq_mul_left hℓ (by omega)
  rw [s21_modColor_class ℓ hℓ I cl N hN, Finset.prod_image (fun x _ y _ h => hinj x y h),
    Finset.prod_filter]
  exact (Fin.prod_univ_eq_prod_range
    (fun j => if (cl : ℕ) + ℓ * j ∈ I then f ((cl : ℕ) + ℓ * j) else 1) N).symm

/-- **The colored block inequality of the chain annuli (Lemma 2.3).** For annuli
`U k ⊆ ann c (a r_k) (b r_k)`, `r_k = r₀ 64^{-k}`, and the residue colouring with
`ℓ ≥ L`, every family of `[0,∞]`-valued variables measurable for the restriction
σ-algebras (field modulo constants) of the levels of one colour satisfies the Hölder
block inequality with exponent `pH > 1` under the normalized LGF law. -/
theorem s21_colored_block_of_annuli {d : ℕ} (hd : 2 ≤ d) {a b pH : ℝ} (ha : 0 < a)
    (hab : a < b) (hpH : 1 < pH) :
    ∃ L : ℕ, ∀ (ℓ : ℕ) (hℓ : 0 < ℓ), L ≤ ℓ → ∀ (c : Space d) (r₀ : ℝ), 0 < r₀ →
      ∀ (U : ℕ → Set (Space d)),
        (∀ k, U k ⊆ HigherDimLQGMetric.ann c (a * (r₀ * 64⁻¹ ^ k)) (b * (r₀ * 64⁻¹ ^ k))) →
      ∀ (I : Finset ℕ) (cl : Fin ℓ) (G : ℕ → Distribution d → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl),
          Measurable[restrictionSigma (id : Distribution d → Distribution d) (U i)] (G i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl), G i ω
            ∂HigherDimLQGMetric.normLGFLaw d) ≤
          ∏ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl),
            (∫⁻ ω, (G i ω) ^ pH ∂HigherDimLQGMetric.normLGFLaw d) ^ (1 / pH) := by
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd
  obtain ⟨κ, hκ, L, hL⟩ := annular_gaussian_block (by omega : 1 ≤ d) ha hab hpH
  refine ⟨L, fun ℓ hℓ hLℓ c r₀ hr₀ U hU I cl G hG => ?_⟩
  classical
  haveI := hprob
  set μ := HigherDimLQGMetric.normLGFLaw d with hμ
  set N := I.sup id + 1 with hNdef
  have hN : ∀ k ∈ I, k < N := fun k hk =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  set r : ℕ → ℝ := fun j => r₀ * 64⁻¹ ^ ((cl : ℕ) + ℓ * j) with hr
  have hrpos : ∀ j, 0 < r j := fun j => by positivity
  have hstep : ∀ j, r (j + 1) ≤ (1 / 2 : ℝ) ^ L * r j := by
    intro j
    have h1 : (64⁻¹ : ℝ) ^ ℓ ≤ (1 / 2 : ℝ) ^ L := by
      calc (64⁻¹ : ℝ) ^ ℓ ≤ (1 / 2 : ℝ) ^ ℓ := by gcongr; norm_num
        _ ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) hLℓ
    have h2 : 0 ≤ r j := (hrpos j).le
    calc r (j + 1) = r j * (64⁻¹ : ℝ) ^ ℓ := by
          simp only [r]
          rw [show (cl : ℕ) + ℓ * (j + 1) = ((cl : ℕ) + ℓ * j) + ℓ by ring, pow_add]
          ring
      _ ≤ r j * (1 / 2 : ℝ) ^ L := mul_le_mul_of_nonneg_left h1 h2
      _ = (1 / 2 : ℝ) ^ L * r j := by ring
  let U' : Fin N → Set (Space d) := fun j =>
    if (cl : ℕ) + ℓ * (j : ℕ) ∈ I then U ((cl : ℕ) + ℓ * (j : ℕ)) else ∅
  let G' : Fin N → Distribution d → ℝ≥0∞ := fun j ω =>
    if (cl : ℕ) + ℓ * (j : ℕ) ∈ I then G ((cl : ℕ) + ℓ * (j : ℕ)) ω else 1
  have hU' : ∀ j : Fin N, U' j ⊆ HigherDimLQGMetric.ann c (a * r j) (b * r j) := by
    intro j
    simp only [U']
    split_ifs
    · exact hU _
    · exact empty_subset _
  have hG' : ∀ j : Fin N,
      Measurable[restrictionSigma (id : Distribution d → Distribution d) (U' j)] (G' j) := by
    intro j
    by_cases h : (cl : ℕ) + ℓ * (j : ℕ) ∈ I
    · have hUj : U' j = U ((cl : ℕ) + ℓ * (j : ℕ)) := if_pos h
      have hGj : G' j = G ((cl : ℕ) + ℓ * (j : ℕ)) := funext fun ω => if_pos h
      rw [hUj, hGj]
      exact hG _ (Finset.mem_filter.mpr ⟨h, s21_modColor_idx ℓ hℓ cl j⟩)
    · have hGj : G' j = fun _ => 1 := funext fun ω => if_neg h
      rw [hGj]
      exact measurable_const
  have hreal : ∀ F : Fin N → Distribution d → ℝ,
      (∀ j, Measurable[restrictionSigma (id : Distribution d → Distribution d) (U' j)] (F j)) →
      (∀ j ω, 0 ≤ F j ω) →
      ∫⁻ ω, ENNReal.ofReal (∏ j, F j ω) ∂μ ≤
        ∏ j, (∫⁻ ω, ENNReal.ofReal (F j ω) ^ pH ∂μ) ^ pH⁻¹ :=
    fun F hF hF0 => hL μ id hnorm.1 c (fun _ => c) r hrpos hstep
      (fun j => by rw [sub_self, norm_zero]; exact mul_nonneg hκ.le (hrpos j).le)
      N U' F hU' hF hF0
  have hblock := S01.blockBound_ennreal μ
    (fun j => restrictionSigma (id : Distribution d → Distribution d) (U' j))
    (fun j => restrictionSigma_le_ambient measurable_id _) (by linarith : (0 : ℝ) < pH)
    hreal G' hG'
  have hL1 : ∀ ω, ∏ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl), G i ω = ∏ j, G' j ω :=
    fun ω => s21_modColor_prod ℓ hℓ I cl N hN (fun i => G i ω)
  have hR1 : ∏ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl),
      (∫⁻ ω, (G i ω) ^ pH ∂μ) ^ (1 / pH) = ∏ j, (∫⁻ ω, G' j ω ^ pH ∂μ) ^ pH⁻¹ := by
    rw [s21_modColor_prod ℓ hℓ I cl N hN (fun i => (∫⁻ ω, (G i ω) ^ pH ∂μ) ^ (1 / pH))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [G']
    split_ifs
    · rw [one_div]
    · simp only [ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]
  rw [hR1]
  simp_rw [hL1]
  exact hblock

end PositiveQMetric

#print axioms PositiveQMetric.s21_modColor_idx
#print axioms PositiveQMetric.s21_modColor_class
#print axioms PositiveQMetric.s21_modColor_prod
#print axioms PositiveQMetric.s21_colored_block_of_annuli
