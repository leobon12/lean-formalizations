import AlmostSureLFPP.MsoCross
import AlmostSureLFPP.MnwMain
import AlmostSureLFPP.EvfMain
import AlmostSureLFPP.SkelChSeamB

/-!
# Step B5, part 4: many good levels, at a depth which depends on the level

`many_var`: the statement `StMANY` for the package, but the test at the level `j` is made at the depth `V j` (in `StMANY` it is one depth `v`). B1F is proved (`Evf.main`), B1N is a hypothesis (`B1NP`). As in `Skel.many_of`, the events of B1 at different levels may come from different depths.
It is used with `V j = v`, and with `V j = w₀ + j`, where every level sees the package at the same depth `w₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

/-- `StB1N` with a side condition `Q ψ q` (nothing, or "`q` is the charge") -/
def B1NP (d : ℕ) [NeZero d] (Q : ℝ → ℝ → Prop) : Prop := ∀ (hd : 3 ≤ d) (K : NoiseKernel d), ∃ l : ℕ, ∀ ψ p B : ℝ, 0 < ψ → 0 < p → 0 ≤ B → ∃ B₁ b : ℝ, 0 ≤ B₁ ∧ 0 ≤ b ∧ ∀ t : Tst, t.Ok → ∃ v₀ : ℝ, 1 ≤ v₀ ∧ ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.noise hd K S hS).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
    ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ P ((World.noise hd K S hS).badHyp o ψ a D t B₁ (v - j)) + ENNReal.ofReal p ∧
      ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (t.loose b).At ψ q a v ((World.noise hd K S hS).M D ω) ((World.noise hd K S hS).T o ψ a v ω) z j

theorem b1np (d : ℕ) [NeZero d] (h : StB1N d) : B1NP d fun _ _ => True := fun hd K => let ⟨l, h⟩ := h hd K; ⟨l, fun ψ p B h1 h2 h3 => let ⟨B₁, b, h4, h5, h⟩ := h ψ p B h1 h2 h3; ⟨B₁, b, h4, h5, fun t ht => let ⟨v, hv, h⟩ := h t ht; ⟨v, hv, fun q D _ hD => h q D hD⟩⟩⟩

/-- in the plane there is no noise model -/
theorem b1n_two : StB1N 2 := fun hd => absurd hd (by norm_num)

theorem many_var [NeZero d] {Q : ℝ → ℝ → Prop} (hN : B1NP d Q) (hd : 2 ≤ d) (k : Option (NoiseKernel d)) (δ cs A : ℝ) (hδ : 0 < δ) (hcs : 0 < cs) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∃ B b : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∃ v₀ C : ℝ, 1 ≤ v₀ ∧ 0 < C ∧
    ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
    ∀ (V : ℕ → ℝ) (R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m ∧ v₀ * vk ρ₀ ≤ V j - j ∧ W.Pkg o ψ a D Λ p₀ (V j - j)) → cs * m ≤ J.card →
      P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q a (V j) (W.M D ω) (W.T o ψ a (V j) ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m))) := by
  have h7 : StJ7 d := Mnw.main d
  have hF : StB1F d := Evf.main d
  classical
  have hcount : ∀ {J : Finset ℕ} {p q : ℕ → Prop}, (∀ j ∈ J, p j → q j) → ({j | j ∈ J ∧ p j}.ncard : ℝ) ≤ ({j | j ∈ J ∧ q j}.ncard : ℝ) := fun {J p q} h =>
    Nat.cast_le.2 (ncard_le_ncard (fun j hj => ⟨hj.1, h j hj.1 hj.2⟩) (J.finite_toSet.subset fun j hj => hj.1))
  cases k with
  | none =>
    obtain ⟨p₀, h0, h1, H⟩ := Mnh.many_scales_nat (d := d) (by omega) (a := 1 / 8) (b := 80) (by norm_num) (by norm_num) hδ hcs A
    refine ⟨1 - p₀, by linarith, fun ψ hψ => ⟨0, 0, le_rfl, le_rfl, fun Λ hΛ => ?_⟩⟩
    obtain ⟨v₀, hv₀, HF⟩ := hF hd ψ (.pkg Λ) hψ hΛ
    refine ⟨v₀, 201 ^ d * 2 ^ d, hv₀, by positivity, ?_⟩
    intro q D hQ hD Ω _ P _ W hW o ρ₀ ho a ha V R m J hR hJ hc
    match W, hW, ho with
    | .field h hh, _, ho =>
      have key : ∀ (z : Space d) (j : ℕ), ∃ E : Set Ω, j ∈ J → Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ P Eᶜ ≤ ENNReal.ofReal (1 - p₀) ∧
          ∀ ω ∈ E, (Tst.pkg Λ).At ψ q a (V j) ((World.field h hh).M D ω) ((World.field h hh).T o ψ a (V j) ω) z j := fun z j => by
        by_cases hj : j ∈ J
        · obtain ⟨E, h1, h2, h3⟩ := HF q D hD P h hh o ρ₀ ho a ha (V j) j z (hJ j hj).2.1
          exact ⟨E, fun _ => ⟨h1, h2.trans (hJ j hj).2.2, h3⟩⟩
        · exact ⟨∅, fun h => absurd h hj⟩
      choose E hE using key
      refine (measure_mono ?_).trans ((H P h hh.1 0 1 R m one_pos (by linarith) (Nat.cast_nonneg m) J hc E fun z _ j hj => ⟨?_, ?_⟩).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro ω ⟨z, hz, h⟩
        rw [mesh_eq] at hz
        refine ⟨z, by simpa using hz, h.trans_le ?_⟩
        rw [← ncard_coe_finset, Finset.coe_filter]
        exact hcount fun j hj h' hω => h' (by obtain ⟨c, hc⟩ := (hE z j hj).2.2 ω hω; exact ⟨c, Tst.On.loose_zero (t := .pkg Λ) hΛ hc⟩)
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
    · refine ⟨0, 0, le_rfl, le_rfl, fun Λ hΛ => ⟨1, 1, le_rfl, one_pos, ?_⟩⟩
      intro q D hQ hD Ω _ P _ W hW
      match W, hW with
      | .noise h3 _ _ _, _ => exact absurd h3 hd3
    obtain ⟨l, HN⟩ := hN hd3 K
    obtain ⟨B, C, hB, hC, H⟩ := H l
    obtain ⟨B₁, b, hB₁, hb, HN⟩ := HN ψ (p₀ / 2) B hψ (by linarith) hB.le
    refine ⟨B₁, b, hB₁, hb, fun Λ hΛ => ?_⟩
    obtain ⟨v₀, hv₀, HN⟩ := HN (.pkg Λ) hΛ
    refine ⟨v₀, C, hv₀, hC, ?_⟩
    intro q D hQ hD Ω _ P _ W hW o ρ₀ ho a ha V R m J hR hJ hc
    match W, hW, ho with
    | .noise _ K' S hS, hW, ho =>
      obtain rfl : K' = K := Option.some.inj hW
      have key : ∀ (z : Space d) (j : ℕ), ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ ENNReal.ofReal p₀ ∧
          (j ∈ J → ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (Tst.pkg (Λ * Real.exp b)).At ψ q a (V j) ((World.noise hd3 K' S hS).M D ω) ((World.noise hd3 K' S hS).T o ψ a (V j) ω) z j) := fun z j => by
        by_cases hj : j ∈ J
        · obtain ⟨E, h1, h2, h3⟩ := HN q D hQ hD P S hS o ρ₀ ho a ha (V j) j z (hJ j hj).2.1
          refine ⟨E, h1, h2.trans ((add_le_add_left (hJ j hj).2.2 _).trans ?_), fun _ => h3⟩
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · exact ⟨univ, ⟨univ, MeasurableSet.univ, ae_eq_refl _⟩, by simp, fun h => absurd h hj⟩
      choose E hE using key
      refine (measure_mono ?_).trans (H P S R m J E hR (fun j hj => (hJ j hj).1) hc fun z j _ => ⟨(hE z j).1, (hE z j).2.1⟩)
      rintro ω ⟨z, hz, h⟩
      exact ⟨z, hz, h.trans_le (hcount fun j hj h' hω => h' ((hE z j).2.2 hj ω hω.1 hω.2))⟩

end AlmostSureLFPP.Mso
