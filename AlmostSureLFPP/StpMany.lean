import AlmostSureLFPP.StpMain
import AlmostSureLFPP.MnwMain

/-!
# Step B3s: MANY uniform in `Λ` from B1 uniform in `Λ`

`StB1Fu`, `StB1Nu` are `Skel.StB1F`, `Skel.StB1N` for the tests `pkg Λ`, with `v₀` chosen before `Λ`. `many_u` is `Skel.many_of` with this order (J6 and J7 are proved and give `C` before the test).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Stp
variable {d : ℕ}

/-- **B1 for the package, field model, uniform in `Λ`**: `v₀` before `Λ`; otherwise `Skel.StB1F` for `t = pkg Λ`. -/
def StB1Fu (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ ψ : ℝ, 0 < ψ → ∃ v₀ : ℝ, 1 ≤ v₀ ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
  (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.field h hh).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
    ∃ E : Set Ω, Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ P Eᶜ ≤ P ((World.field h hh).badHyp o ψ a D (.pkg Λ) 0 (v - j)) ∧ ∀ ω ∈ E, (Tst.pkg Λ).At ψ q a v ((World.field h hh).M D ω) ((World.field h hh).T o ψ a v ω) z j

/-- **B1 for the package, noise model, uniform in `Λ`**: `v₀` before `Λ`; otherwise `Skel.StB1N` for `t = pkg Λ`. -/
def StB1Nu (d : ℕ) [NeZero d] : Prop := ∀ (hd : 3 ≤ d) (K : NoiseKernel d), ∃ l : ℕ, ∀ ψ p B : ℝ, 0 < ψ → 0 < p → 0 ≤ B → ∃ B₁ b v₀ : ℝ, 0 ≤ B₁ ∧ 0 ≤ b ∧ 1 ≤ v₀ ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.noise hd K S hS).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
    ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ P ((World.noise hd K S hS).badHyp o ψ a D (.pkg Λ) B₁ (v - j)) + ENNReal.ofReal p ∧
      ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → ((Tst.pkg Λ).loose b).At ψ q a v ((World.noise hd K S hS).M D ω) ((World.noise hd K S hS).T o ψ a v ω) z j

theorem many_u [NeZero d] (hF : StB1Fu d) (hN : StB1Nu d) : StMANYu d := by
  have h7 : StJ7 d := Mnw.main d
  classical
  intro hd k δ cs A hδ hcs
  have hcount : ∀ {J : Finset ℕ} {p q : ℕ → Prop}, (∀ j ∈ J, p j → q j) → ({j | j ∈ J ∧ p j}.ncard : ℝ) ≤ ({j | j ∈ J ∧ q j}.ncard : ℝ) := fun {J p q} h =>
    Nat.cast_le.2 (ncard_le_ncard (fun j hj => ⟨hj.1, h j hj.1 hj.2⟩) (J.finite_toSet.subset fun j hj => hj.1))
  cases k with
  | none =>
    obtain ⟨p₀, h0, h1, H⟩ := Mnh.many_scales_nat (d := d) (by omega) (a := 1 / 8) (b := 80) (by norm_num) (by norm_num) hδ hcs A
    refine ⟨1 - p₀, by linarith, fun ψ hψ => ?_⟩
    obtain ⟨v₀, hv₀, HF⟩ := hF hd ψ hψ
    refine ⟨0, 0, v₀, 201 ^ d * 2 ^ d, le_rfl, le_rfl, hv₀, by positivity, fun Λ hΛ => ?_⟩
    replace HF := HF Λ hΛ
    obtain ⟨t, hte⟩ : ∃ t, t = Tst.pkg Λ := ⟨_, rfl⟩
    have ht : t.Ok := hte ▸ hΛ
    rw [← hte] at HF ⊢
    intro q D hD Ω _ P _ W hW o ρ₀ ho a ha v R m J hR hJ hc
    match W, hW, ho with
    | .field h hh, _, ho =>
      have key : ∀ (z : Space d) (j : ℕ), ∃ E : Set Ω, j ∈ J → Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ P Eᶜ ≤ ENNReal.ofReal (1 - p₀) ∧
          ∀ ω ∈ E, t.At ψ q a v ((World.field h hh).M D ω) ((World.field h hh).T o ψ a v ω) z j := fun z j => by
        by_cases hj : j ∈ J
        · obtain ⟨E, h1, h2, h3⟩ := HF q D hD P h hh o ρ₀ ho a ha v j z (hJ j hj).2.1
          exact ⟨E, fun _ => ⟨h1, h2.trans (hJ j hj).2.2, h3⟩⟩
        · exact ⟨∅, fun h => absurd h hj⟩
      choose E hE using key
      refine (measure_mono ?_).trans ((H P h hh.1 0 1 R m one_pos (by linarith) (Nat.cast_nonneg m) J hc E fun z _ j hj => ⟨?_, ?_⟩).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro ω ⟨z, hz, h⟩
        rw [mesh_eq] at hz
        refine ⟨z, by simpa using hz, h.trans_le ?_⟩
        rw [← ncard_coe_finset, Finset.coe_filter]
        exact hcount fun j hj h' hω => h' (by obtain ⟨c, hc⟩ := (hE z j hj).2.2 ω hω; exact ⟨c, hc.loose_zero ht⟩)
      · rw [← rad_eq]; exact (hE z j hj).1
      · have h3 : 1 ≤ P (E z j) + P (E z j)ᶜ := by rw [← measure_univ (μ := P), ← union_compl_self (E z j)]; exact measure_union_le _ _
        have h4 : ENNReal.ofReal p₀ + ENNReal.ofReal (1 - p₀) = 1 := by rw [← ENNReal.ofReal_add h0 (by linarith)]; norm_num
        have h5 := h3.trans (add_le_add_right (hE z j hj).2.1 _)
        rw [← h4] at h5
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5
      · have h6 : (1 + R) ^ d ≤ (2 : ℝ) ^ d * R ^ d := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) d
        have h7 : (0 : ℝ) ≤ 2 ^ (-(A * (m : ℝ))) := Real.rpow_nonneg two_pos.le _
        have h8 : (201 : ℝ) ^ d * (1 + R) ^ d ≤ 201 ^ d * 2 ^ d * R ^ d := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
        exact mul_le_mul_of_nonneg_right h8 h7
  | some K =>
    obtain ⟨p₀, h0, H⟩ := h7 hd K (1 / 8) 80 δ cs A (by norm_num) (by norm_num) hδ hcs
    refine ⟨p₀ / 2, by linarith, fun ψ hψ => ?_⟩
    by_cases hd3 : 3 ≤ d
    swap
    · refine ⟨0, 0, 1, 1, le_rfl, le_rfl, le_rfl, one_pos, fun Λ hΛ => ?_⟩
      intro q D hD Ω _ P _ W hW
      match W, hW with
      | .noise h3 _ _ _, _ => exact absurd h3 hd3
    obtain ⟨l, HN⟩ := hN hd3 K
    obtain ⟨B, C, hB, hC, H⟩ := H l
    obtain ⟨B₁, b, v₀, hB₁, hb, hv₀, HN⟩ := HN ψ (p₀ / 2) B hψ (by linarith) hB.le
    refine ⟨B₁, b, v₀, C, hB₁, hb, hv₀, hC, fun Λ hΛ => ?_⟩
    replace HN := HN Λ hΛ
    obtain ⟨t, hte⟩ : ∃ t, t = Tst.pkg Λ := ⟨_, rfl⟩
    rw [← hte] at HN ⊢
    intro q D hD Ω _ P _ W hW o ρ₀ ho a ha v R m J hR hJ hc
    match W, hW, ho with
    | .noise _ K' S hS, hW, ho =>
      obtain rfl : K' = K := Option.some.inj hW
      have key : ∀ (z : Space d) (j : ℕ), ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ ENNReal.ofReal p₀ ∧
          (j ∈ J → ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (t.loose b).At ψ q a v ((World.noise hd3 K' S hS).M D ω) ((World.noise hd3 K' S hS).T o ψ a v ω) z j) := fun z j => by
        by_cases hj : j ∈ J
        · obtain ⟨E, h1, h2, h3⟩ := HN q D hD P S hS o ρ₀ ho a ha v j z (hJ j hj).2.1
          refine ⟨E, h1, h2.trans ((add_le_add_left (hJ j hj).2.2 _).trans ?_), fun _ => h3⟩
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · exact ⟨univ, ⟨univ, MeasurableSet.univ, ae_eq_refl _⟩, by simp, fun h => absurd h hj⟩
      choose E hE using key
      refine (measure_mono ?_).trans (H P S R m J E hR (fun j hj => (hJ j hj).1) hc fun z j _ => ⟨(hE z j).1, (hE z j).2.1⟩)
      rintro ω ⟨z, hz, h⟩
      exact ⟨z, hz, h.trans_le (hcount fun j hj h' hω => h' ((hE z j).2.2 hj ω hω.1 hω.2))⟩

/-- **B3s from B1 with `v₀` uniform in `Λ`**; J1, J6, J7 are proved. -/
theorem main_b1 [NeZero d] (hF : StB1Fu d) (hN : StB1Nu d) : StB3s d := main_u (many_u hF hN)

end AlmostSureLFPP.Stp
