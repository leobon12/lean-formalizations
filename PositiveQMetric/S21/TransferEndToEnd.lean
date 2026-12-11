import PositiveQMetric.S21.TransferAssembly
import PositiveQMetric.S21.MenuContacts

/-!
# SV-21.18 end to end: `S21TransferCountData` from named inputs and PR-SV-21-B's steps

From the named inputs of SV-21.6/.9 (S18's crossing input, S18's attachment input for all points
of the regions `V_i` (canonical only), S18's working-label input,
the canonical density, the internal-metric modulus input, a choice of admissible level sets,
grid-supported working labels) this packet constructs the SV-21.6/.9 data (menus, threshold,
accuracy `ε^b/16`, minimal length `ℓ₀`, modulus scale `ρ_m`, menu exponent `Ecost`); for these
data, PR-SV-21-B's SV-21.10–.17 conclusions (output map on `S21VisitedBinData`, `hEv`, `hinv`,
`hF`, `hshift`, with `r` large against `Ecost`) and the working-site upper environment give
`S21TransferCountData` (`s21_transferCountData_assembled`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

open Classical in
/-- **SV-21.18's transfer/count data from the named inputs and PR-SV-21-B's steps.** -/
theorem s21_transferCountData_of_inputs (p : Parameters) (hQ : 0 ≤ Q p) (Dc Ec : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hC : 0 < C) (hAH : 0 < AH)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (hV₁ : ∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁)
    (hV₂ : ∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 1) (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hU₁ : U₁ ⊆ cappedConstraint 0 1) (hU₂ : U₂ ⊆ cappedConstraint 0 1)
    (hshell : S18ShellCrossingQuantileInput (normLGFLaw p.d) (fun ω => (Ec ω).toExtMetric) (s21Unit p 1 0))
    (hcomp : ∀ᵐ ω ∂(normLGFLaw p.d), ∀ x y,
      (Ec ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ec ω).toExtMetric) U₁
      (s21Unit p 1 0) (fun _ x => x ∈ V₁))
    (hatt₂ : S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ec ω).toExtMetric) U₂
      (s21Unit p 1 0) (fun _ x => x ∈ V₂))
    (G : Set ℤ) (hworkI : S18WorkingLabelConcentrationInput (normLGFLaw p.d) Work G)
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ec ω).toExtMetric) (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc
      outerRatio AH)
    (hmodI : S21InternalModulusInput (normLGFLaw p.d) (fun ω => (Dc ω).toExtMetric) (s21Unit p 1 0) 1)
    {pStar κ lam a bexp : ℝ} (hpStar : 0 < pStar) (hbexp : 1 ≤ bexp) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (Jf : ℝ → Set ℤ)
    (hJf : ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
      (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard)
    (hgrid : ∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4))) :
    ∃ (εMax CM Ecost ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (uf : ℝ → ℝ),
      0 < εMax ∧ 0 ≤ CM ∧ 0 < ℓ₀ ∧ 0 < ρm ∧
      ∀ (r k : ℕ)
        (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
        (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
        (M α H K κ₂ : ℝ), 1 ≤ k → 0 < α → α < 1 → 0 ≤ K → 0 ≤ κ₂ → (37 : ℝ) ^ p.d ≤ H →
        0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α) →
        Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) →
        (∀ ε ∈ Ioo 0 εMax, ∀ g, S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)) →
        (∀ ε ∈ Ioo 0 εMax, ∀ g e b (V : Finset (Space p.d)),
          e ∈ W₁ ε ×ˢ W₂ ε →
          b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
          V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
          S21VisitedBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) (ε ^ bexp / 16) ℓ₀ AH
            (Jf ε) V₁ V₂ U₁ U₂ e b V →
          ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
            out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) →
        (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) →
        (∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
            (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) →
        (∀ ε e b Z, IsCMBounded (F ε e b Z) M) →
        (∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ((((s21BinUniverse p.d b).powersetCard m).filter
              (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
            K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) →
        S21TransferCountData (normLGFLaw p.d) (fun g => (Dc g).toExtMetric)
          (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF⟩ := s21_transfer_fields
    (normLGFLaw p.d) Dc Ec (fun R g => s21Unit p R 0 g) (s21Unit p) Work one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    (s21_attachment_of_region _ (fun g => (Dc g).toExtMetric) _ _ V₁ U₁ C _ hatt₁)
    (s21_attachment_of_region _ (fun g => (Dc g).toExtMetric) _ _ V₂ U₂ C _ hatt₂)
    G hworkI hκc hratio hcan hmodI
    (p₀ := pStar / 8) (by positivity) hbexp
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 8)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρm hAH
  set εM := min ε₁ (min ε₂ (min ε₃ (1 / 64))) with hεM
  have hεM0 : 0 < εM := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (by norm_num)))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε => ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  refine ⟨εM, max CM 0, Ecost, ℓ₀, ρm, W₁, W₂, uf, hεM0, le_max_right _ _, hℓ₀, hρm,
    fun r k Ev F M α H K κ₂ hk hα0 hα1 hK hκ₂ hH hγ hdecay henv hmap hEv hinv hF hshift => ?_⟩
  exact s21_transferCountData_assembled p hQ Dc Ec Work W₁ W₂ uf (fun ε => ε ^ bexp / 16) Jf Ev F
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 8)
    (by linarith : pStar / 8 + pStar / 8 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0 hα1 hK hκ₂ hγ
    hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2, hJ⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h4 ε hε)
      exact ⟨hu1, hu2, hJ (Jf ε) hJW hJG hJd⟩)
    (fun ε hε => (hJf ε hε.1 (h4 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε g => henv ε hε g) hgrid
    (fun ε hε g e b V he hb hV h2k hd => hmap ε hε g e b V he hb hV h2k hd) hEv
    (fun ε hε e he b hb m hm => hinv ε hε e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε hε e he b hb m hm)

end PositiveQMetric

#print axioms PositiveQMetric.s21_transferCountData_of_inputs
