import PositiveQMetric.S21.HoutData
import PositiveQMetric.S21.B_TransferCount

/-!
# SV-21.18: `S21TransferCountData` from both provers' steps

PR-SV-21-B's `s21B_transferCountData_of_steps_ae` instantiated with this packet's SV-21.6/.9
objects at radius `1` (canonical law, field `id`, unit `s21Unit p 1 0`): menus
`W₁ ε ×ˢ W₂ ε` of rational pairs, class bins `s21Bins`, class universes `s21BinUniverse`,
`q = 2^{-n}`, the event "visited bin data with the `v_ε` bound", and the failure set
"transfer failure ∪ lower-range failure ∪ comparison failure". Hypotheses: the per-scale
outputs of this packet's theorems (`s21_transfer_fields`, `s21_unit_lower_range_small_B`,
`s21_bin_constants_small`, the working-site environment, grid-supported working labels) and
PR-SV-21-B's SV-21.10–.17 conclusions for these objects (`hmap`, `hEv`, `hinv`, `hF`,
`hshift`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

open Classical in
/-- **SV-21.18's transfer/count data from both provers' steps.** -/
theorem s21_transferCountData_assembled (p : Parameters) (hQ : 0 ≤ Q p) (Dc Ec : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C AH pStar κ lam a ρm ℓ₀ θ₀ p₀ η εMax CM Ecost M α H K κ₂ : ℝ} {r k : ℕ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (uf δf : ℝ → ℝ) (Jf : ℝ → Set ℤ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
    (hk : 1 ≤ k) (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a) (hℓ₀ : 0 < ℓ₀)
    (hAH : 0 < AH) (hθ₀ : 0 < θ₀) (hη : 0 ≤ η) (hp₀η : p₀ + η ≤ pStar / 4)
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
        B ∪ {g | S21VisitedMenuDataFar (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) ℓ₀ AH ρm (Jf ε)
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
    (henv : ∀ ε ∈ Ioo 0 εMax, ∀ g, S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε))
    (hgrid : ∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    -- PR-SV-21-B's SV-21.10–.17 conclusions for these objects
    (hmap : ∀ ε ∈ Ioo 0 εMax, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε → b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
      S21VisitedBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) (δf ε) ℓ₀ AH (Jf ε)
        V₁ V₂ U₁ U₂ e b V →
      ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I))
    (hEv : ∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id))
    (hinv : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (id g) (F ε e b Z) ∈ Ev ε e b Z))
    (hF : ∀ ε e b Z, IsCMBounded (F ε e b Z) M)
    (hshift : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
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
  obtain ⟨ε₃, hε₃, htwo⟩ := s21_class_bin_two_k hv₀ hθ₀ k (B₀ := B₀)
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
        B ∪ {g | S21VisitedMenuDataFar (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) ℓ₀ AH ρm (Jf ε)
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
        S21VisitedBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) (δf ε) ℓ₀ AH (Jf ε)
          V₁ V₂ U₁ U₂ e b V} with hevent
  set bad : ℝ → Set (Distribution p.d) := fun ε => Bf ε ∪ Lo ε ∪ Cmᶜ with hbad
  refine s21B_transferCountData_of_steps_ae hd2 (normLGFLaw p.d) id hnorm
    (fun g => (Dc g).toExtMetric) (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)
    (fun ε => W₁ ε ×ˢ W₂ ε) (fun ε => s21Bins B₀ θ₀ ε) (fun _ _ b => s21BinUniverse p.d b) Ev F
    (fun _ b => (2 : ℝ)⁻¹ ^ b.1) event bad r k 2 hk (εMax := εM) (v₀ := v₀) (CM := CM) (CB := CB)
    (M := M) (α := α) (H := H) (K := K) (κ₂ := κ₂) (θ₀ := θ₀) (Ecost := Ecost)
    hεM0 hεM1 hv₀ hCM hCB.le hα0 hα1 (le_trans (one_le_pow₀ (by norm_num)) hH) hK hκ₂ hθ₀.le hγ hdecay
    (fun ε hε => hmenu ε (hsub ε hε))
    (fun ε hε => ((hbinsF ε (hsub1 ε hε)).1).trans (by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (fun ε hε => hv1 ε (hsub2 ε hε))
    (fun ε hε b hb => ((hbinsF ε (hsub1 ε hε)).2 b hb).1)
    ?_ ?_ ?_ hEv
    (fun ε hε e he b hb m hm => hinv ε (hsub ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb => le_trans ((hbinsF ε (hsub1 ε hε)).2 b hb).2
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε e he b hb m hm => hshift ε (hsub ε hε) e he b hb m hm)
  · -- htransfer
    intro ε hε
    obtain ⟨hu1, hu2, -⟩ := hT ε (hsub ε hε)
    refine ⟨uf ε, hu1, hu2, fun g hg => ?_⟩
    obtain ⟨-, hW⟩ := hBf ε (hsub ε hε)
    rcases hW hg with hb | hv
    · exact Or.inl (Or.inl (Or.inl hb))
    by_cases hlo : g ∈ Lo ε
    · exact Or.inl (Or.inl (Or.inr hlo))
    by_cases hcm : g ∈ Cm
    swap
    · exact Or.inl (Or.inr hcm)
    right
    obtain ⟨hεe, hρ, habs⟩ := hside ε (hsub ε hε)
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := s21_visited_bin_data p hQ (Dc g).toExtMetric
      (Ec g).toExtMetric g (Work g) (Jf ε) (W₁ ε) (W₂ ε) hC hε.1 hεe hκ hlam ha hℓ₀ hAH hθ₀.le hCB
      hcm (hJ ε (hsub ε hε)) hρ habs hlo (henv ε (hsub ε hε) g) (hgrid g)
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
          (normLGFLaw p.d).real Cmᶜ :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    have h2 := (hBf ε (hsub ε hε)).1
    have h3 : (normLGFLaw p.d).real (Lo ε) ≤ η :=
      ENNReal.toReal_le_of_le_ofReal hη (hlow ε (hsub ε hε))
    have h4 : (normLGFLaw p.d).real Cmᶜ = 0 := by
      simp only [Measure.real, hCm0, ENNReal.toReal_zero]
    linarith
  · -- hout
    intro ε hε g hg
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := hg
    have h2k : 2 * k ≤ V.card := htwo ε hε.1 (hsub3 ε hε) (s21WinFinset ε) b hb V.card hvb
    obtain ⟨out, hout⟩ := hmap ε (hsub ε hε) g e b V he hb hVU h2k hdata
    exact ⟨e, he, b, hb, V, hVU, hvb, h2k, out, hout⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_transferCountData_assembled
