import PositiveQMetric.S21.T21R5R4FInputs
import PositiveQMetric.S21.T21R5R4G

/-!
# R7-F3Final (3/4): field 3's final bundle `T21R5TailFieldBandsR4F` and `Asm6TransferCountField`

The R4G bundle (`S21/T21R5R4G.lean`) with the R4F field inputs in its tail, re-run through the
member-indexed chain:
* `t21r5r4f_transferCountData_assembled` (copy of `t21r5r4_transferCountData_assembled`,
  `S21/T21R5R4M.lean:514`): bins `s21Bins ×ˢ Fin nF`, density `v₀/(nF+1)` (pigeonhole over the
  members), bin count `CB·(nF+1)`;
* `T21R5R4TailF` (copy of `T21R5R4TailG`): the certificate is `T21R5LabelCertF` (family), and the
  step clauses are replaced by the field inputs `T21R5cFieldInputsR4F` (zone at the collar gap,
  the tie, R5′);
* `T21R5InputR4F`, `t21r5_transferCountDataR4F` (copies of `T21R5InputR4G`,
  `t21r5_transferCountDataR4G`; the competitor must be strong, for R5′'s shift clause);
* `t21r5r4f_inputR4F_of_tail_bands`, `Interfaces.T21R5InputFieldR4F`,
  `Interfaces.T21R5TailFieldBandsR4F` and the target
  **`Interfaces.t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F`**.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 LQGMetric.MetricGeometry

/-! ### The transfer assembly with member-indexed bins -/

open Classical in
/-- **Copy of `t21r5r4_transferCountData_assembled`** (`S21/T21R5R4M.lean:514`) with member-indexed
bins: the output map on bin data `V` returns a member `κm` and a subset `V' ⊆ V` with
`|V| ≤ nF·|V'|` (and outputs in the events of `(b, κm)` when `2k ≤ |V'|`); the generic transfer
`s21B_transferCountData_of_steps_ae` runs on the bins `s21Bins ×ˢ Fin nF` with density
`v₀/(nF+1)` and bin count `CB·(nF+1)`. -/
theorem t21r5r4f_transferCountData_assembled (p : Parameters) (hQ : 0 ≤ Q p) (Dc Ec : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C AH pStar κ lam a ρm ℓ₀ θ₀ p₀ η ηU εMax CM Ecost M α H K κ₂ r₁ r₂ : ℝ} {r k nF : ℕ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (uf δf Δf : ℝ → ℝ) (Jf : ℝ → Set ℤ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Finset (Space p.d) →
      Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Finset (Space p.d) →
      C(Space p.d, ℝ))
    (hk : 1 ≤ k) (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a) (hℓ₀ : 0 < ℓ₀)
    (hAH : 0 < AH) (hθ₀ : 0 < θ₀) (hη : 0 ≤ η) (hηU : 0 ≤ ηU)
    (hp₀η : p₀ + η + ηU ≤ pStar / 4)
    (hεMax : 0 < εMax) (hCM : 0 ≤ CM)
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hκ₂ : 0 ≤ κ₂)
    (hγ : 0 ≤ α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : Ecost < (α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ))
    (hH : (37 : ℝ) ^ p.d ≤ H)
    (hCE : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y))
    -- this packet's per-scale outputs
    (hmenu : ∀ ε ∈ Ioo 0 εMax, (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost))
    (hT : ∀ ε ∈ Ioo 0 εMax, C / 2 ≤ uf ε ∧ uf ε < C ∧ ∃ B : Set (Distribution p.d),
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5cShellNMM (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) (Δf ε) ℓ₀ AH ρm r₁ r₂
          (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))})
    (hJ : ∀ ε ∈ Ioo 0 εMax, Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1)
    (hlow : ∀ ε ∈ Ioo 0 εMax, normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
        ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
      ENNReal.ofReal η)
    (hside : ∀ ε ∈ Ioo 0 εMax, ε ≤ Real.exp (-1) ∧ 3 * ε * lam ≤ ρm ∧
      AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (henv : ∀ ε ∈ Ioo 0 εMax, normLGFLaw p.d
      {g | ¬ S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤ ENNReal.ofReal ηU)
    (hgrid : ∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    -- PR-SV-21-B's SV-21.10–.17 conclusions for these objects
    (hmap : ∀ ε ∈ Ioo 0 εMax, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε → b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      V ⊆ s21BinUniverse p.d b → V.Nonempty →
      T21R5SaBinDataM p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) C (δf ε) (Δf ε) ℓ₀ AH ρm
        r₁ r₂ (Jf ε)
        V₁ V₂ U₁ U₂ e b V →
      ∃ (κm : Fin nF) (V' : Finset (Space p.d)), V' ⊆ V ∧ (V.card : ℝ) ≤ nF * V'.card ∧
        (2 * k ≤ V'.card → ∃ out : Finset (Space p.d) → Finset (Space p.d),
          ∀ I ∈ V'.powersetCard k, out I ⊆ I ∧ r ≤ (out I).card ∧
            id g ∈ Ev ε e (b, κm) (out I)))
    (hEv : ∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id))
    (hinv : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b : (ℕ × ℤ) × Fin nF, b.1 ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b.1).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (id g) (F ε e b Z) ∈ Ev ε e b Z))
    (hF : ∀ ε e b Z, IsCMBounded (F ε e b Z) M)
    (hshift : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b : (ℕ × ℤ) × Fin nF, b.1 ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b.1).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dc g).toExtMetric)
      (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  obtain ⟨ε₁, CB₀, hε₁, hε₁h, hCB₀, hbinsF⟩ := s21_bins_fields (θ₀ := θ₀) hB₀0 p.d
  set CB := CB₀ + 1 with hCBdef
  have hCB : 0 < CB := by linarith
  set v₀ := 7 * ℓ₀ / (48 * AH) / (2 * CB) with hv₀def
  have hv₀ : 0 < v₀ := by positivity
  obtain ⟨ε₂, hε₂, hε₂1, hv1⟩ := s21_v_le_one hv₀
  have hnF1 : (0 : ℝ) < (nF : ℝ) + 1 := by positivity
  set v₀' := v₀ / ((nF : ℝ) + 1) with hv₀'def
  have hv₀' : 0 < v₀' := div_pos hv₀ hnF1
  obtain ⟨ε₃, hε₃, htwo⟩ := s21_class_bin_two_k hv₀' hθ₀ k (B₀ := B₀)
  set εM := min εMax (min ε₁ (min ε₂ ε₃)) with hεM
  have hεM0 : 0 < εM := lt_min hεMax (lt_min hε₁ (lt_min hε₂ hε₃))
  have hεM1 : εM ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (hε₁h.trans (by norm_num)))
  have hsub : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εMax := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hsub1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hsub2 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₂ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hsub3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the transfer failure sets
  have hT' : ∀ ε : ℝ, ∃ B : Set (Distribution p.d), ε ∈ Ioo 0 εMax →
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5cShellNMM (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) (Δf ε) ℓ₀ AH ρm r₁ r₂
          (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))} := by
    intro ε
    by_cases hε : ε ∈ Ioo 0 εMax
    · obtain ⟨-, -, B, hB, hW⟩ := hT ε hε
      exact ⟨B, fun _ => ⟨hB, hW⟩⟩
    · exact ⟨∅, fun h => absurd h hε⟩
  choose Bf hBf using hT'
  set Lo : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
      ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
      s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g}
    with hLo
  set Cm := {g : Distribution p.d | ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y)} with hCm
  have hCm0 : normLGFLaw p.d Cmᶜ = 0 := ae_iff.mp hCE
  set event : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ e ∈ W₁ ε ×ˢ W₂ ε,
      ∃ b ∈ s21Bins B₀ θ₀ ε, ∃ V ⊆ s21BinUniverse p.d b,
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        T21R5SaBinDataM p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) C (δf ε) (Δf ε) ℓ₀ AH ρm
        r₁ r₂ (Jf ε)
          V₁ V₂ U₁ U₂ e b V} with hevent
  set Up : ℝ → Set (Distribution p.d) := fun ε =>
    {g | ¬ S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} with hUp
  set bad : ℝ → Set (Distribution p.d) := fun ε => Bf ε ∪ Lo ε ∪ Cmᶜ ∪ Up ε with hbad
  refine s21B_transferCountData_of_steps_ae hd2 (normLGFLaw p.d) id hnorm
    (fun g => (Dc g).toExtMetric) (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)
    (fun ε => W₁ ε ×ˢ W₂ ε) (fun ε => s21Bins B₀ θ₀ ε ×ˢ (Finset.univ : Finset (Fin nF)))
    (fun _ _ b => s21BinUniverse p.d b.1) Ev F
    (fun _ b => (2 : ℝ)⁻¹ ^ b.1.1) event bad r k 2 hk (εMax := εM) (v₀ := v₀') (CM := CM)
    (CB := CB * ((nF : ℝ) + 1))
    (M := M) (α := α) (H := H) (K := K) (κ₂ := κ₂) (θ₀ := θ₀) (Ecost := Ecost)
    hεM0 hεM1 hv₀' hCM (by positivity) hα0 hα1 (le_trans (one_le_pow₀ (by norm_num)) hH) hK hκ₂
    hθ₀.le hγ hdecay
    (fun ε hε => hmenu ε (hsub ε hε))
    (fun ε hε => by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
      have h1 := ((hbinsF ε (hsub1 ε hε)).1).trans (by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity) :
          CB₀ * Real.log ε⁻¹ ^ 2 ≤ CB * Real.log ε⁻¹ ^ 2)
      have h2 : (0 : ℝ) ≤ CB * Real.log ε⁻¹ ^ 2 := by positivity
      calc ((s21Bins B₀ θ₀ ε).card : ℝ) * (nF : ℝ) ≤ CB * Real.log ε⁻¹ ^ 2 * ((nF : ℝ) + 1) :=
            mul_le_mul h1 (by linarith) (Nat.cast_nonneg _) h2
        _ = CB * ((nF : ℝ) + 1) * Real.log ε⁻¹ ^ 2 := by ring)
    (fun ε hε => le_trans (div_le_div_of_nonneg_right (div_le_self hv₀.le (by linarith))
      (by positivity)) (hv1 ε (hsub2 ε hε)))
    (fun ε hε b hb => ((hbinsF ε (hsub1 ε hε)).2 b.1 (Finset.mem_product.mp hb).1).1)
    ?_ ?_ ?_ hEv
    (fun ε hε e he b hb m hm => hinv ε (hsub ε hε) e he b (Finset.mem_product.mp hb).1 m hm) hF
    (fun ε hε e he b hb => le_trans ((hbinsF ε (hsub1 ε hε)).2 b.1 (Finset.mem_product.mp hb).1).2
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε e he b hb m hm => hshift ε (hsub ε hε) e he b (Finset.mem_product.mp hb).1 m hm)
  · -- htransfer
    intro ε hε
    obtain ⟨hu1, hu2, -⟩ := hT ε (hsub ε hε)
    refine ⟨uf ε, hu1, hu2, fun g hg => ?_⟩
    obtain ⟨-, hW⟩ := hBf ε (hsub ε hε)
    rcases hW hg with hb | hv
    · exact Or.inl (Or.inl (Or.inl (Or.inl hb)))
    by_cases hlo : g ∈ Lo ε
    · exact Or.inl (Or.inl (Or.inl (Or.inr hlo)))
    by_cases hcm : g ∈ Cm
    swap
    · exact Or.inl (Or.inl (Or.inr hcm))
    by_cases hup : g ∈ Up ε
    · exact Or.inl (Or.inr hup)
    have henvg : S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε) := by
      by_contra h; exact hup h
    right
    obtain ⟨hεe, hρ, habs⟩ := hside ε (hsub ε hε)
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := t21r5r4_visited_bin_data p hQ (Dc g).toExtMetric
      (Ec g).toExtMetric g (Work g) (Jf ε) (W₁ ε) (W₂ ε) hC hε.1 hεe hκ hlam ha hℓ₀ hAH hθ₀.le hCB
      hcm (hJ ε (hsub ε hε)) hρ habs hlo henvg (hgrid g)
      ((hbinsF ε (hsub1 ε hε)).1.trans (by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hv
    refine ⟨e, he, b, hb, V, hVU, ?_, hdata⟩
    have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
    have heq : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) = v₀ := by
      rw [hv₀def]; field_simp
    rw [heq] at hvb
    exact hvb
  · -- hbad
    intro ε hε
    have h1 : (normLGFLaw p.d).real (bad ε) ≤
        (normLGFLaw p.d).real (Bf ε) + (normLGFLaw p.d).real (Lo ε) +
          (normLGFLaw p.d).real Cmᶜ + (normLGFLaw p.d).real (Up ε) :=
      (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)
    have h2 := (hBf ε (hsub ε hε)).1
    have h3 : (normLGFLaw p.d).real (Lo ε) ≤ η :=
      ENNReal.toReal_le_of_le_ofReal hη (hlow ε (hsub ε hε))
    have h4 : (normLGFLaw p.d).real Cmᶜ = 0 := by
      simp only [Measure.real, hCm0, ENNReal.toReal_zero]
    have h5 : (normLGFLaw p.d).real (Up ε) ≤ ηU :=
      ENNReal.toReal_le_of_le_ofReal hηU (henv ε (hsub ε hε))
    linarith
  · -- hout: the largest member class of the bin data (factor `nF + 1` in `v₀`)
    intro ε hε g hg
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := hg
    have hε1 : ε < 1 := hε.2.trans_le hεM1
    have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε.1).mpr hε1)
    have hv : 0 < v₀ / (Real.log ε⁻¹) ^ 2 := div_pos hv₀ (pow_pos hlog 2)
    have hq : (0 : ℝ) < (2 : ℝ)⁻¹ ^ b.1 := by positivity
    have hVne : V.Nonempty := by
      rw [← Finset.card_pos]
      by_contra hc
      push Not at hc
      have h0 : V.card = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul] at hvb
      linarith
    obtain ⟨κm, V', hV'V, hcard, hout⟩ := hmap ε (hsub ε hε) g e b V he hb hVU hVne hdata
    have hvb' : v₀' / (Real.log ε⁻¹) ^ 2 ≤ (V'.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 := by
      have h1 : (V.card : ℝ) ≤ ((nF : ℝ) + 1) * V'.card :=
        hcard.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      have h2 : v₀ / (Real.log ε⁻¹) ^ 2 ≤ ((nF : ℝ) + 1) * ((V'.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1) :=
        hvb.trans (by nlinarith)
      rw [hv₀'def, div_div, mul_comm ((nF : ℝ) + 1), ← div_div, div_le_iff₀ hnF1]
      linarith
    have h2k : 2 * k ≤ V'.card := htwo ε hε.1 (hsub3 ε hε) (s21WinFinset ε) b hb V'.card hvb'
    obtain ⟨out, hout'⟩ := hout h2k
    exact ⟨e, he, (b, κm), Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩, V',
      hV'V.trans hVU, hvb', h2k, out, hout'⟩
/-! ### The tail and the bundle -/

open Classical in
/-- **The tail of `T21R5InputR4F`** (copy of `T21R5R4TailG`, `S21/T21R5R4G.lean:144`): for every
middle shell `γ₁ < r₁ < r₂ < γ₂` and every `ℓ₀, ρm, W₁, W₂`, working objects with the density,
the certificate `T21R5LabelCertF` (gap crossing, thin-shell contract, construction event), the
window, grid and guarded-environment clauses, and the field inputs `T21R5cFieldInputsR4F` (in place
of the step clauses, which follow for every `Ecost`: `t21r5r4f_steps_of_fieldInputs`). -/
def T21R5R4TailF (p : Parameters) (Ecan Dcomp : Rule p) (C AH γ₁ γ₂ : ℝ)
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ) {nF : ℕ}
    (Fam : Fin nF → T21R5ProfileShape p.d) (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    (ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ) : Prop :=
  ∀ (ℓ₀ ρm r₁ r₂ : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
    γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
    ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
      0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
      -- Q45 + R5′ + T3c: every working label carries the local certificate
      (∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric
        (Ecan g).toExtMetric g aX εA qR Hr Rsh z j) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
      (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
        (gridPoint ((64 : ℝ) ^ j / 4))) ∧
      (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
        {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
          ENNReal.ofReal ηU) ∧
      T21R5cFieldInputsR4F p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ γ₁ γ₂ W₁ W₂ V₁ V₂ U₁ U₂ Work
        Jf εS Fam ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ Rsh

open Classical in
/-- **Field 3's bundle, final retype** (copy of `T21R5InputR4G`, `S21/T21R5R4G.lean:203`): the
geometry, F3-U and T2's attachment conjuncts verbatim; the certificate constants (`aX` the gap
quantile, `gain` Prop. 13.42's insertion gain); the profile family `Fam` with common outer radius
`ρS < Rsh 0`, R5′'s `ρS < ρX < 4`; the construction event `Wc`, local on `t21r5w2VB 5` with marginal
`qc` (`T21R5W2LocalClause`, T3c) and implying the family contract (`T21R5ConstructionImplies`); and
the tail `T21R5R4TailF`. -/
def T21R5InputR4F (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ) (nF : ℕ)
    (Fam : Fin nF → T21R5ProfileShape p.d) (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    (qc ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    -- F3-U (QAUDIT-9 §G2.1): the buffers inside the collar bands
    V₁ ⊆ U₁ ∧ V₂ ⊆ U₂ ∧
    (∀ x ∈ U₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ U₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- the certificate's constants
    0 < aX ∧ 0 < εA ∧ 0 < cR ∧ cR < C ∧ qR = εA / (cR + εA) ∧ 0 ≤ Hr ∧ 0 ≤ c₁ ∧ c₁ < C ∧
    0 < b₀ ∧ 0 ≤ ε₀ ∧ StrictMono Rsh ∧ (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) ∧
    -- Q45: the family's common outer radius; R5′'s gap annulus
    (∀ κ', (Fam κ').ρ₂ = ρS) ∧ ρS < Rsh 0 ∧ ρS < ρX ∧ ρX < 4 ∧
    -- (c): the construction event, local on annuli with a marginal, implying the family contract
    T21R5W2LocalClause p 5 Wc qc ∧ T21R5ConstructionImplies p Ecan Dcomp Fam Wc gain c₁ b₀ ε₀ ∧
    -- T2: polynomial `Ecan`-menus for the one-path two-sided good contacts of each collar
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₁ x) ∧
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₂ x) ∧
    T21R5R4TailF p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp Fam Wc ρS ρX gain aX εA cR qR Hr
      c₁ b₀ ε₀ Rsh

/-! ### The transfer -/

/-- **`S21TransferCountData` from the final bundle** (copy of `t21r5_transferCountDataR4G`,
`S21/T21R5R4G.lean:272`, with a strong competitor): the collars force `1 ≤ β₁ ≤ γ₁` and
`γ₂ ≤ β₂ < 2`; the tail at `ρg = min ρm (1/16)` and the middle shell `r₁ = γ₁ + (γ₂−γ₁)/4`,
`r₂ = γ₂ − (γ₂−γ₁)/4` gives the field inputs, hence the member-indexed step clauses
(`t21r5r4f_steps_of_fieldInputs`, with `1 ≤ γ₁ < γ₂ ≤ 4`); the assembly
`t21r5r4f_transferCountData_assembled` runs on the band-restricted labels `s21GuardWork`. -/
theorem t21r5_transferCountDataR4F (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR4F p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hQ : 0 ≤ Q p := hE.1.le
  have hshell := t21r5a_shellZero_strong p hE
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, nF, Fam, Wc, qc, ρS, ρX, gain,
    aX, εA, cR, qR, Hr, c₁, b₀, ε₀, Rsh, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂', hγ₁, hγ, hV₁, hV₂, hVU₁, hVU₂,
    hU₁γ, hU₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ, hlam, ha, -, hεA, -, -,
    hqRe, -, -, -, -, -, hRsh, hRsh', hFamρ, hρRsh, hρX, hρX4, -, himp, hatt₁, hatt₂,
    hsteps⟩ := hin
  have hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1 := fun x hx => hU₁γ x (hVU₁ hx)
  have hV₂γ : ∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0) := fun x hx => hU₂γ x (hVU₂ hx)
  -- (1) the collars force `β₁ ≤ γ₁` and `γ₂ ≤ β₂`: test points `β_i · e₀`
  have hρe : ∀ t : ℝ, cubicalRadius (t • EuclideanSpace.single (⟨0, by omega⟩ : Fin p.d) (1 : ℝ)
      - 0 : Space p.d) = |t| := fun t => by
    rw [sub_zero]; exact t21r5r4_cubicalRadius_smul_single _ t
  have hγ₁β : β₁ ≤ γ₁ := by
    have hb : |β₁| = β₁ := abs_of_pos (by linarith)
    have hx := hV₁ (β₁ • EuclideanSpace.single (⟨0, by omega⟩ : Fin p.d) (1 : ℝ))
      (by rw [hρe, hb]; linarith) (by rw [hρe, hb]; linarith)
    have := hV₁γ _ hx
    rw [hρe, hb] at this
    linarith
  have hγ₂β : γ₂ ≤ β₂ := by
    have hb : |β₂| = β₂ := abs_of_pos (by linarith)
    have hx := hV₂ (β₂ • EuclideanSpace.single (⟨0, by omega⟩ : Fin p.d) (1 : ℝ))
      (by rw [hρe, hb]; linarith) (by rw [hρe, hb]; linarith)
    have := hV₂γ _ hx
    rw [hρe, hb] at this
    linarith
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t21r5r4a_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    hatt₁ hatt₂
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  -- (2) the tail at the guarded far radius `ρg = min ρm (1/16)`, and its step clauses
  set ρg : ℝ := min ρm (1 / 16) with hρgdef
  have hρg0 : 0 < ρg := lt_min hρm (by norm_num)
  have hρgm : ρg ≤ ρm := min_le_left _ _
  have hρg16 : ρg ≤ 1 / 16 := min_le_right _ _
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hcert, hJf, hgrid, henv, hFI⟩ :=
    hsteps ℓ₀ ρg (γ₁ * 1 + (γ₂ * 1 - γ₁ * 1) / 4) (γ₂ * 1 - (γ₂ * 1 - γ₁ * 1) / 4) W₁ W₂ hℓ₀
      hρg0 (by linarith) (by linarith) (by linarith)
  obtain ⟨r, k, Ev, F, M, α, H, K, κ₂, hk, hα0, hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv,
    hF, hshift⟩ := t21r5r4f_steps_of_fieldInputs p Ecan Dcomp (Ecost := Ecost) W₁ W₂ V₁ V₂ U₁ U₂
      Work Jf Fam hθ₀ hE hD hcomp hV₁c hV₂c hU₁c hU₂c hVU₁ hVU₂
      (fun x hx => by have := hU₁γ x hx; rwa [mul_one] at this)
      (fun x hx => by have := hU₂γ x hx; rwa [mul_one] at this) hV₁K hV₂K (by linarith) hγ
      (by linarith) hAH.le hεA hqRe hRsh hRsh' hFamρ hρRsh hρX hρX4 hcert himp hFI
  obtain ⟨εU, hεU, henvU⟩ := henv (pStar / 16) (by positivity)
  obtain ⟨ε₄, hε₄, hTJ⟩ := hTW Work G hdense
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 16)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρg0 hAH
  set εV := min εS εU with hεV
  have hεV0 : 0 < εV := lt_min hεS hεU
  set εM := min ε₁ (min ε₄ (min εV (min ε₂ (min ε₃ (1 / 64))))) with hεM
  have hεM0 : 0 < εM :=
    lt_min hε₁ (lt_min hε₄ (lt_min hεV0 (lt_min hε₂ (lt_min hε₃ (by norm_num)))))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h4 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₄ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hSV : ∀ ε ∈ Ioo 0 εM, ε < εV := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_left _ _)⟩
  have hU' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εU := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_right _ _)⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h64 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  -- (3) the band of the guarded labels contains every transfer label
  have hg₁ : 1 / 4 + ρg + 1 / 128 ≤ γ₁ * 1 + (γ₂ * 1 - γ₁ * 1) / 4 := by linarith
  have hg₂ : γ₂ * 1 - (γ₂ * 1 - γ₁ * 1) / 4 + 1 / 128 ≤ 4 - ρg := by linarith
  have hlev : ∀ ε ∈ Ioo 0 εM, ∀ j ∈ Jf ε, (64 : ℝ) ^ j ≤ 2 * (1 / 128) := fun ε hε j hj => by
    have hjW := (hJf ε hε.1 (h64 ε hε)).1 hj
    have := hjW.2
    have := h64 ε hε
    linarith
  exact t21r5r4f_transferCountData_assembled p hQ Dcomp Ecan
    (fun g => s21GuardWork p.d (Work g) ρg) W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    (fun ε => ε ^ bexp)
    Jf Ev F (CM := max CM 0)
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by linarith : pStar / 8 + pStar / 16 + pStar / 16 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0
    hα1 hK hκ₂ hγ' hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h64 ε hε)
      obtain ⟨B, hB, hBsub⟩ := hTJ ε (h4 ε hε) (Jf ε) hJW hJG hJd
      refine ⟨hu1, hu2, B, hB, fun g hg => ?_⟩
      rcases hBsub hg with hb | hv
      · exact Or.inl hb
      · exact Or.inr (t21r5r4g_shellNMM_guard hρgm zero_le_one (hlev ε hε) hg₁ hg₂ hv))
    (fun ε hε => (hJf ε hε.1 (h64 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε => (measure_mono (fun g (hg : g ∈ {g : Distribution p.d | ¬ S21UpperEnv p
        (Ecan g).toExtMetric g (s21GuardWork p.d (Work g) ρg) C κ lam a ρg (Jf ε)}) =>
        show g ∈ {g : Distribution p.d | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a
          ρg (Jf ε)} from fun hG => hg (s21_upperEnv_guard_of_G hG))).trans
      (henvU ε (hU' ε hε)))
    (fun g z j hw => hgrid g z j hw.1)
    (fun ε hε g e b V he hb hV hVne hd => hmap ε (hS' ε hε) g e b V he hb hV hVne
      (t21r5r4g_binDataM_mono (fun _ _ hw => hw.1) hd)) hEv
    (fun ε hε e he b hb m hm => hinv ε (hS' ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε (hS' ε hε) e he b hb m hm)

/-! ### Field-level forms -/

/-- **T2 discharges both attachment conjuncts of `T21R5InputR4F` at band collars** (copy of
`t21r5r4g_inputR4G_of_tail_bands`, `S21/T21R5R4G.lean:422`). -/
theorem t21r5r4f_inputR4F_of_tail_bands (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ} (h65 : 65 / 64 ≤ β₁) (hβ₁ : β₁ < β₁')
    (hβ₁b : β₁' < b₁) (hb₁γ : b₁ ≤ γ₁) (hγ : γ₁ < γ₂) (hγa₂ : γ₂ ≤ a₂) (ha₂β : a₂ < β₂)
    (hβ₂ : β₂ < β₂') (h127 : β₂' ≤ 127 / 64) (ha₁ : 1 / 4 ≤ a₁) (ha₁β : a₁ < β₁)
    (hb₂β : β₂' < b₂) (hb₂ : b₂ ≤ 4)
    {κ lam a bexp : ℝ} (hbexp : 1 ≤ bexp) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a)
    {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    {qc ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (haX : 0 < aX) (hεA : 0 < εA) (hcR : 0 < cR) (hcRC : cR < C) (hqR : qR = εA / (cR + εA))
    (hHr : 0 ≤ Hr) (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hb₀ : 0 < b₀) (hε₀ : 0 ≤ ε₀)
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4)
    (hFamρ : ∀ κ', (Fam κ').ρ₂ = ρS) (hρRsh : ρS < Rsh 0) (hρX : ρS < ρX) (hρX4 : ρX < 4)
    (hloc : T21R5W2LocalClause p 5 Wc qc)
    (himp : T21R5ConstructionImplies p Ecan Dcomp Fam Wc gain c₁ b₀ ε₀)
    (htail : T21R5R4TailF p Ecan Dcomp C AH γ₁ γ₂ (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
      (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp Fam Wc ρS ρX gain aX εA cR qR Hr
      c₁ b₀ ε₀ Rsh) :
    T21R5InputR4F p Ecan Dcomp C AH := by
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, t2attBand p.d β₁ β₁', t2attBand p.d β₂ β₂',
    t2attBand p.d a₁ b₁, t2attBand p.d a₂ b₂, κ, lam, a, bexp, nF, Fam, Wc, qc, ρS, ρX, gain, aX,
    εA, cR, qR, Hr, c₁, b₀, ε₀,
    Rsh, by linarith, hβ₁, by linarith, hβ₂, by linarith, by linarith, hγ, ?_, ?_, ?_, ?_, ?_, ?_,
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact ha₁ (by linarith), t2att_band_isCompact (by linarith) hb₂, ?_, ?_, ?_, ?_,
    hbexp, hκ, hlam, ha, haX, hεA, hcR, hcRC, hqR, hHr, hc₁, hc₁C, hb₀, hε₀, hRsh, hRsh',
    hFamρ, hρRsh, hρX, hρX4, hloc, himp,
    t2att_midMenuInput_band p hcan hE hC hcomp ha₁ ha₁β h65 hβ₁.le (by linarith) hβ₁b
      (by linarith),
    t2att_midMenuInput_band p hcan hE hC hcomp (by linarith) ha₂β (by linarith) hβ₂.le h127 hb₂β
      hb₂,
    htail⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; linarith [hx.2]
  · intro x hx; linarith [hx.1]
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

namespace Interfaces

/-- **Field 3's field, final retype** (`T21R5InputFieldR4G` with `T21R5InputR4F`). -/
def T21R5InputFieldR4F (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5InputR4F p Ecan Dcomp C AH

/-- **The final field as `Theorem12OpenInputs6.transferCount`** (copy of
`t21r5r4g_asm6TransferCountField`): by `t21r5_transferCountDataR4F`. -/
theorem t21r5r4f_asm6TransferCountField (p : Parameters) (h : T21R5InputFieldR4F p) :
    Asm6TransferCountField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ κc AH₀ pS₀ hκc hpS₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, pS₀, hAH₀, hpS₀, le_rfl, fun hcan =>
    t21r5_transferCountDataR4F p Ecan Dcomp hE hD hopt.1 hAH hpS₀ hκc.le hopt.2.1 hcan hin⟩

/-- **Target: `T21R5TailFieldBandsR4F`** (copy of `T21R5TailFieldBandsR4G`,
`S21/T21R5R4G.lean:493`): what remains of `T21R5InputFieldR4F` once T2 has discharged the
attachment conjuncts — band collars, the certificate's constants, the family with common outer
radius, R5′'s gap annulus, the local construction event implying the family contract, and the tail
`T21R5R4TailF` (density, certificate, window, grid, guarded environment, field inputs
`T21R5cFieldInputsR4F`). -/
def T21R5TailFieldBandsR4F (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧
          ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam a bexp : ℝ) (nF : ℕ)
            (Fam : Fin nF → T21R5ProfileShape p.d)
            (Wc : Distribution p.d → Space p.d → ℤ → Prop)
            (qc ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ),
          65 / 64 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < b₁ ∧ b₁ ≤ γ₁ ∧ γ₁ < γ₂ ∧ γ₂ ≤ a₂ ∧ a₂ < β₂ ∧
          β₂ < β₂' ∧ β₂' ≤ 127 / 64 ∧ 1 / 4 ≤ a₁ ∧ a₁ < β₁ ∧ β₂' < b₂ ∧ b₂ ≤ 4 ∧
          1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
          0 < aX ∧ 0 < εA ∧ 0 < cR ∧ cR < C ∧ qR = εA / (cR + εA) ∧ 0 ≤ Hr ∧ 0 ≤ c₁ ∧ c₁ < C ∧
          0 < b₀ ∧ 0 ≤ ε₀ ∧ StrictMono Rsh ∧ (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) ∧
          (∀ κ', (Fam κ').ρ₂ = ρS) ∧ ρS < Rsh 0 ∧ ρS < ρX ∧ ρX < 4 ∧
          T21R5W2LocalClause p 5 Wc qc ∧ T21R5ConstructionImplies p Ecan Dcomp Fam Wc gain c₁ b₀ ε₀ ∧
          T21R5R4TailF p Ecan Dcomp C AH γ₁ γ₂ (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
            (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp Fam Wc ρS ρX gain aX εA cR qR
            Hr c₁ b₀ ε₀ Rsh

/-- **T2's discharge for `T21R5InputR4F` in field form** (`t21r5r4f_inputR4F_of_tail_bands`). -/
theorem t21r5r4f_inputFieldR4F_of_tailFieldBandsR4F (p : Parameters)
    (h : T21R5TailFieldBandsR4F p) : T21R5InputFieldR4F p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, β₁, β₁', β₂, β₂', γ₁, γ₂, a₁, b₁, a₂, b₂, κ, lam, a, bexp, nF, Fam, Wc, qc,
    ρS, ρX, gain, aX, εA, cR, qR, Hr, c₁, b₀, ε₀, Rsh, h65, hβ₁, hβ₁b, hb₁γ, hγ, hγa₂, ha₂β, hβ₂,
    h127, ha₁, ha₁β, hb₂β, hb₂, hbexp, hκ, hlam, ha, haX, hεA, hcR, hcRC, hqR, hHr, hc₁, hc₁C, hb₀,
    hε₀, hRsh, hRsh', hFamρ, hρRsh, hρX, hρX4, hloc, himp, htail⟩ :=
    h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t21r5r4f_inputR4F_of_tail_bands p hCan hE hopt.1 hopt.2.1 h65 hβ₁ hβ₁b hb₁γ
    hγ hγa₂ ha₂β hβ₂ h127 ha₁ ha₁β hb₂β hb₂ hbexp hκ hlam ha Fam Wc haX hεA hcR hcRC hqR hHr hc₁
    hc₁C hb₀ hε₀ hRsh hRsh' hFamρ hρRsh hρX hρX4 hloc himp htail⟩

/-- **Target (R7-F3Final): field 3 from the final tail at band collars, in
`Theorem12OpenInputs6`'s form.** -/
theorem t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F (p : Parameters)
    (h : T21R5TailFieldBandsR4F p) : Asm6TransferCountField p :=
  t21r5r4f_asm6TransferCountField p (t21r5r4f_inputFieldR4F_of_tailFieldBandsR4F p h)

end Interfaces

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4f_transferCountData_assembled
#print axioms PositiveQMetric.t21r5_transferCountDataR4F
#print axioms PositiveQMetric.t21r5r4f_inputR4F_of_tail_bands
#print axioms PositiveQMetric.Interfaces.t21r5r4f_asm6TransferCountField
#print axioms PositiveQMetric.Interfaces.t21r5r4f_inputFieldR4F_of_tailFieldBandsR4F
#print axioms PositiveQMetric.Interfaces.t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F
