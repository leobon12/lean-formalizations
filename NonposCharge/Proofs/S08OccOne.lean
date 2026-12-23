import NonposCharge.Proofs.S08OccLoc

/-!
# Proposition 8.2 (`prop:occupation`), part 11: one scale

`one_scale` collects Step 1: the constants, and for every scale an event `𝓑_j^ε` of small probability which is determined by the noise near the annulus and contains the event that the
annulus is not good.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs.Occ

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The choice of `b₀`. -/
theorem exists_base {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) (C' : ℝ) : ∃ (b₀ : ℕ) (W : ℝ), W = (2 : ℝ) ^ (b₀ : ℝ) ∧ 1 ≤ W ∧ C' ≤ W ∧ R ≤ W ∧ IsBaseShift K b₀ := by
  obtain ⟨b₀, hb₀⟩ := pow_unbounded_of_one_lt (max (R * 2 ^ 9) C') (one_lt_two (α := ℝ))
  obtain ⟨W, hWb⟩ : ∃ W : ℝ, W = (2 : ℝ) ^ (b₀ : ℝ) := ⟨_, rfl⟩
  have hWn : W = 2 ^ b₀ := by rw [hWb, Real.rpow_natCast]
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have hRW : R * 2 ^ 9 ≤ W := by rw [hWn]; exact (le_max_left _ _).trans hb₀.le
  have hW1 : 1 ≤ W := by rw [hWn]; exact one_le_pow₀ one_le_two
  refine ⟨b₀, W, hWb, hW1, by rw [hWn]; exact (le_max_right _ _).trans hb₀.le, le_trans (by nlinarith) hRW, R, hR, ?_⟩
  rw [Real.rpow_neg two_pos.le, ← hWb, Real.rpow_neg two_pos.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hRW

theorem one_scale (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ b₀ : ℕ, IsBaseShift K b₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ p : ℝ, 0 < p → ∃ (Λ : ℕ) (ρ₁ : ℝ), 0 < ρ₁ ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200),
      ∀ {Ω : Type*} {mY : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} (T S' : Setup K P) (X : MeshPoints S' ξ) (z : Space d) (j n : ℕ), 12 ≤ j → j + b₀ + Λ ≤ n →
        S'.W = (fun v => T.W (noiseSim ((j + b₀ : ℕ) : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v)) →
        (∀ s t : ℝ, s ≤ t → ∀ᵐ ω ∂P, ∀ y, T.H (((j + b₀ : ℕ) : ℝ) + s) (((j + b₀ : ℕ) : ℝ) + t) (aff z ((2 : ℝ) ^ (-((j + b₀ : ℕ) : ℝ))) y) ω = S'.H s t y ω) →
        (∀ k n, Measurable[mY] (X.unif k n)) →
        ∃ Bε : Set Ω, MeasurableSet[(noiseBlockSigma P T.W (labelRegion b₀ z j) ⊔ mY) ⊔
            ⨆ (l : ℝ) (_ : 0 ≤ l) (x ∈ (annA : Set (Space d))), MeasurableSpace.comap
              (T.H ((j - 12 : ℕ) : ℝ) ((j : ℕ) + l) (z + (2 : ℝ) ^ (-((j : ℕ) : ℝ)) • x)) inferInstance] Bε ∧
          P Bε ≤ ENNReal.ofReal p ∧
          ∀ᵐ ω ∂P, ¬ AnnGood ξ (fun x => T.H 0 (n : ℝ) x ω) z ((2 : ℝ) ^ (-(j : ℝ))) (ρ₁ * T.envR ξ η n) →
            starNorm (T.coarseIncr 12 z j ω) ≤ ENNReal.ofReal ε → ω ∈ Bε := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨C', hC', hdt⟩ := good_depth_tail hd R
  obtain ⟨b₀, W, hWb, hW1, hCW, hRW, hbase⟩ := exists_base hR C'
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨K₀, -, henv⟩ := envelope_properties hd K hξ hq
  obtain ⟨C₁, -, htail⟩ := hdt K hR ξ hξ hq (geoA (by omega) hW1) K₀ P₀ hP₀
  obtain ⟨C₀, m₀, hC₀, hcore⟩ := core_good hd hξ hq hW1 hP₀ K₀ C₁
  obtain ⟨c₁, D₁, hc₁, -, htail⟩ := htail C₀ hC₀
  refine ⟨b₀, hbase, fun ε hε0 p hp => ?_⟩
  obtain ⟨Λ, s₀, Λ₁, hm₀, hs₀, hΛ₁, hbad⟩ := exists_bad_prob (ξ := ξ) (one_pos.trans_le hW1) K (fun B => ⟨geoA (by omega) hW1, C₀, P₀, m₀, B⟩) (C := D₁) hc₁ m₀ 12 b₀ hp
  obtain ⟨ρ₀, hρ₀, hcore⟩ := hcore Λ s₀ hs₀
  refine ⟨Λ, Real.exp (2 * ξ * (ε + Λ₁)) * ρ₀, by positivity, fun η hη {Ω mY} _ {P} T S' X z j n hj hn hW' hSH hYu => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : DepthParam d, D = ⟨geoA (by omega) hW1, C₀, P₀, m₀, S'.envProfile ξ η⟩ := ⟨_, rfl⟩
  have hprof := (henv η hη S').2.1
  have hΛM : Λ ≤ n - (j + b₀) := by omega
  have hdep := fun (m : ℕ) (h1 : m₀ ≤ m) (h2 : m ≤ n - (j + b₀)) =>
    htail m₀ X _ _ hprof.1 ((n - (j + b₀) : ℕ) : ℝ≥0) ⟨_, rfl⟩ m h1 (by exact_mod_cast h2)
  have hgood := annGood_of_not_bad hd hξ hWb (D := D) hρ₀.le (η := η) (Λ₁ := Λ₁) T S' X z (j := j) (b := 12) (n := n) hj (by omega) hSH
      (hD ▸ hcore X η hprof.1 hprof.2 _) hε0.le
  refine ⟨badA X D W (n - (j + b₀)) Λ s₀ ∪ badB T z j 12 b₀ Λ₁, MeasurableSet.union ?_ ?_, ?_, ?_⟩
  · refine (le_sup_left : noiseBlockSigma P T.W (labelRegion b₀ z j) ⊔ mY ≤ _) _
      (measurableSet_badA X hR z hWb hRW hW' hYu (by rw [hD]; exact fun u hu => hu) hCW ?_)
    rw [hD]
    exact (hdep Λ hm₀ hΛM).2
  · exact (le_sup_right : _ ≤ (noiseBlockSigma P T.W (labelRegion b₀ z j) ⊔ mY) ⊔ _) _ (measurableSet_badB T z j 12 b₀ Λ₁)
  · rw [hD]
    exact hbad T S' X (S'.envProfile ξ η) _ (fun m h1 h2 => (hdep m h1 h2).1) hΛM z j hj
  · filter_upwards [hgood] with ω hω hB1 hs
    by_contra hcon
    rw [mem_union, not_or] at hcon
    exact hB1 (by rw [mul_assoc]; exact hω hcon.1 hcon.2 hs)

end NonposCharge.Proofs.Occ
