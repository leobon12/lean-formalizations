import NonposCharge.Proofs.S09CertB

/-!
# Lemma 9.7 (`lem:certcons`), consequences of a certificate: assembly
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- **Lemma 9.7** (`lem:certcons`), consequences of a certificate, with
`C = 2 · 17^d (1 - 2^{-1/40})⁻¹ + |ξq| + 1 + 2ξ`. -/
theorem certificate_consequences (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (n : ℕ∞) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
      IsLocallyRegular D → IsLocallyRegular E → Certified ξ q L n η D E →
      ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ l : ℕ, L ≤ l → (l : ℕ∞) ≤ n →
      ∀ (φ : Space d → ℝ) (P : ℝ → Space d) (a b α β : ℝ) (x : ℝ → Space d) (h : IsLevelPath X φ P a b α β x l),
      (∀ i : ℕ, l ≤ i → (i : ℕ∞) ≤ n →
        (∫⁻ τ in Icc α β, ENNReal.ofReal (uFun ξ q η i (x τ)) ≤
            ENNReal.ofReal (C * L * (2 : ℝ) ^ (-(i : ℝ))) * X.len P a b ∧
          ∫⁻ τ in Icc α β, gFun ξ q η n i (x τ) ≤
            ENNReal.ofReal (C * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * X.len P a b) ∧
        ∀ I₀ : Set ℝ, MeasurableSet I₀ → I₀ ⊆ Icc α β → ∀ V : Set (Space d), MeasurableSet V →
          (∀ τ ∈ I₀, cbox (x τ) ((2 : ℝ) ^ (2 - (i : ℝ))) ⊆ V) →
          ∫⁻ τ in I₀, ENNReal.ofReal (uFun ξ q η i (x τ)) ≤
              ENNReal.ofReal (C * L * (2 : ℝ) ^ (-(i : ℝ))) * lenIn X P h.curve h.finite V ∧
            ∫⁻ τ in I₀, gFun ξ q η n i (x τ) ≤
              ENNReal.ofReal (C * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * lenIn X P h.curve h.finite V) ∧
      ENNReal.ofReal ((β - α) * (2 : ℝ) ^ (-(C * L * l))) ≤ X.len P a b ∧
      ∀ T : Set (Space d), IsCubeUnion l T → IsConnected T → supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA →
        ∀ X' : ExtMetric (Space d), X' = D ∨ X' = E →
        ∀ (φ' : Space d → ℝ) (P' : ℝ → Space d) (a' b' α' β' : ℝ) (x' : ℝ → Space d),
          IsLevelPath X' φ' P' a' b' α' β' x' l → (∀ τ ∈ Icc α β, x τ ∈ T) → (∀ τ ∈ Icc α' β', x' τ ∈ T) →
          ∃ τ ∈ Icc α β, ∃ τ' ∈ Icc α' β', intDist E (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) (x τ) (x' τ') ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + ENNReal.ofReal (C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) *
              (X.len P a b / ENNReal.ofReal (β - α) + X'.len P' a' b' / ENNReal.ofReal (β' - α')) := by
  have hC1 := one_le_certConst d
  have hq := abs_nonneg (ξ * q)
  refine ⟨2 * certConst d + (|ξ * q| + 1 + 2 * ξ), by positivity, ?_⟩
  set C := 2 * certConst d + (|ξ * q| + 1 + 2 * ξ) with hC
  have hC2 : 2 * certConst d ≤ C := by linarith
  have hC3 : certConst d ≤ C := by linarith
  intro L n η D E _ hD hE hc X hDE l hl hln φ P a b α β x h
  have hX : ∀ Y : ExtMetric (Space d), Y = D ∨ Y = E → IsLocallyRegular Y := by
    rintro Y (rfl | rfl)
    exacts [hD, hE]
  have hXr := hX X hDE
  have hmono : ∀ (y : ℝ) (e : ℝ≥0∞), ENNReal.ofReal (certConst d * L * (2 : ℝ) ^ y) * e ≤
      ENNReal.ofReal (C * L * (2 : ℝ) ^ y) * e := fun y e => by gcongr
  have gen : ∀ i : ℕ, l ≤ i → (i : ℕ∞) ≤ n → ∀ I₀ : Set ℝ, MeasurableSet I₀ → I₀ ⊆ Icc α β → ∀ V : Set (Space d),
      MeasurableSet V → (∀ τ ∈ I₀, cbox (x τ) ((2 : ℝ) ^ (2 - (i : ℝ))) ⊆ V) →
      ∫⁻ τ in I₀, ENNReal.ofReal (uFun ξ q η i (x τ)) ≤
          ENNReal.ofReal (C * L * (2 : ℝ) ^ (-(i : ℝ))) * lenIn X P h.curve h.finite V ∧
        ∫⁻ τ in I₀, gFun ξ q η n i (x τ) ≤
          ENNReal.ofReal (C * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * lenIn X P h.curve h.finite V :=
    fun i hi hin I₀ hI₀ hI V hV hIV =>
      ⟨(level_u hXr hc hDE hl h hi hin hI₀ hI hV hIV).trans (hmono _ _),
        (level_g hXr hc hDE hl h hi hI₀ hI hV hIV).trans (hmono _ _)⟩
  refine ⟨fun i hi hin => ⟨?_, gen i hi hin⟩, level_len hξ hXr hc hDE hl hln h le_rfl, ?_⟩
  · have h1 := gen i hi hin _ measurableSet_Icc subset_rfl univ MeasurableSet.univ fun _ _ => subset_univ _
    rwa [lenIn_univ hXr] at h1
  · intro T hT hTc hTA X' hDE' φ' P' a' b' α' β' x' h' hxT hxT'
    obtain ⟨τ, hτ, h1⟩ := exists_level_g_le hξ hXr hc hDE hl hln h
    obtain ⟨τ', hτ', h2⟩ := exists_level_g_le hξ (hX X' hDE') hc hDE' hl hln h'
    refine ⟨τ, hτ, τ', hτ', (hc.connect l hl hln T hT hTc hTA _ (hxT τ hτ) _ (hxT' τ' hτ')).trans ?_⟩
    refine add_le_add le_rfl ((mul_le_mul' le_rfl (add_le_add h1 h2)).trans ?_)
    rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
    gcongr ENNReal.ofReal ?_ * _
    calc (L : ℝ) * (2 * certConst d * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l))
        = 2 * certConst d * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) := by ring
      _ ≤ C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) := by gcongr

end NonposCharge.Proofs
