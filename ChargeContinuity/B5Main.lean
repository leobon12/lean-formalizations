import ChargeContinuity.B5Link
import ChargeContinuity.B5Fld
import ChargeContinuity.B5Num

/-!
# `StB5` (links, Lemma 2.1(b)): `main : Skel.StB3 d K → Skel.StB5 d K`

Sites: `O j ω` the open sites, `B4.eligible e1 O O`: the site, its child and all `∗`-neighbours of its child are open. Representatives: the good points of the open main sites, `reps`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist IsKernelRadius)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B5
open Skel

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem routes_pr {C ε : ℝ} (hC : 0 ≤ C) (h0 : 0 < ε) (h1 : ε ≤ 1) (d k : ℕ) : C * Real.exp (d * ((0 : ℕ) + 3) * k - (k : ℝ) ^ 2) ≤ Pr (1 / 2) (C + 3 * d) ε k := by
  rw [pr_eq]
  have h2 := div_log_le (ε ^ 2 * (k : ℝ) ^ 2) (by positivity) k
  have h3 : ε ^ 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := mul_le_of_le_one_left (by positivity) (pow_le_one₀ h0.le h1)
  refine mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) d]) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have h4 : 0 ≤ C * (k : ℝ) := by positivity
  push_cast; nlinarith

/-- **`StB5` (links, Lemma 2.1(b)).** -/
theorem main (hB3 : StB3 d K) : StB5 d K := by
  intro hd
  obtain ⟨⟨C₀, hC₀, hloc⟩, ⟨cd, hcd, hopen⟩, hcost⟩ := hB3 hd
  obtain ⟨cK, hcK⟩ := NonposCharge.Proofs.exists_isKernelRadius K
  have hcK0 : 0 < cK := one_pos.trans_le hcK.1
  set th : ℝ≥0∞ := min (B4.thrN d 8 e1 cK C₀) 1 with hth
  have hth0 : 0 < th := lt_min (B4.thrN_pos _ _ _ _ _) one_pos
  have hth1 : th ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hp : 0 < th.toReal := ENNReal.toReal_pos hth0.ne' hth1
  refine ⟨cd * th.toReal, by positivity, fun b Λ R₀ A hR₀ hA => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hL0 : 0 ≤ L0 d := by unfold L0; positivity
  obtain ⟨Cr, Λ₄, hCr, hΛ₄, hroutes⟩ := routes2_noise hd (ℓ := 8) (by norm_num) (e1 : Zd d) (A := A + 1 / 32) (B := R₀) (by linarith) hR₀ 0
  set Λ₁ := Λ₄ + A + 1 / 32 + 2 * L0 d with hΛ₁
  have hΛ₁0 : 0 < Λ₁ := by linarith
  set η := 1 / (2 * (|b| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨c, C, hc, hC, hfield⟩ := field_tail K hd R₀ Λ₁ η hΛ₁0.le hη0
  obtain ⟨Φ, hΦ, hthr⟩ := thresh (M₀ := 2 ^ |Λ| * (3 + 3 * Λ₄)) (by positivity)
  refine ⟨Λ₁, min (1 / 2) c, (Cr + 3 * d) + C, Φ, hΛ₁0, by positivity, by positivity, hΦ, ?_⟩
  intro χ D β T R hD hβ hβ' hR hUp Ω _ P S
  have := S.isProbabilityMeasure
  set O : ℕ → Ω → Set (Zd d) := fun j ω => {i | OpenSite S χ D β T R j i ω} with hO
  have hN : ∀ j z, B4.IsNoiseEvent S (B4.near 8 cK C₀ j z) {ω | z ∉ O j ω} := fun j z => by
    obtain ⟨F, hF, hFe⟩ := (hloc χ D β T R hD.fam hβ hβ' hD.countable hD.pos hR).1 S cK hcK j z
    exact ⟨Fᶜ, hF.compl, hFe.compl⟩
  have hPr : ∀ j z, P {ω | z ∉ O j ω} ≤ B4.thrN d 8 e1 cK C₀ := fun j z => by
    refine (hopen χ D β T R th.toReal _ hD.fam hβ hβ' hD.countable hD.pos hR hp le_rfl hUp S j z).trans ?_
    rw [ENNReal.ofReal_toReal hth1]; exact min_le_left _ _
  set G : ℕ → Ω → Set (Zd d) := fun j ω => B4.mainSites (B4.eligible (e1 : Zd d) (fun j => O j ω) (fun j => O j ω) j) (B4.side 8 (e1 : Zd d) (A + 1 / 32) R₀ 0 j) with hG
  refine ⟨fun ω k => reps S χ D β T R (fun j => G j ω) ω k, fun ω k z ⟨i, _, h1, h2⟩ => ⟨i, h1, h2⟩, fun g hg ε k hε hε1 hk => ?_⟩
  have h1 : Off P (Pr (1 / 2) (Cr + 3 * d) ε k) _ := Off.le (hroutes hcK0 hC₀.le S (O := O) (Q := O) hN hN hPr hPr k) (routes_pr hCr.le hε hε1 d k)
  have h2 := (h1.and (hfield S g hg ε k hε) (pr_nonneg (by positivity) k) (pr_nonneg hC.le k)).le (pr_add (by positivity) hC.le k)
  refine h2.of_ae ?_
  filter_upwards [ae_weyl hD S k, ae_weyl hD S (k + 1)] with ω hw hw' ⟨⟨hnear, hrt⟩, f₀, f₁, hf₀, hf₁, hf⟩ x hx
  have hxB : ∀ i, |x i| ≤ R₀ := fun i => by
    have h3 := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h3
    exact h3.trans (mem_closedBall_zero_iff.1 hx)
  refine linked_of (B := R₀) (M := S.H 0 k x ω + η * (ε * k)) (δ := η * (ε * k)) (Λ₂ := |Λ|) hD hR hA hΛ₄ le_rfl (le_abs_self _) (abs_nonneg _) (fun j => B4.eligible_subset _ _ _ j) hnear hrt
    (fun j i z h3 h4 => hcost χ D β T R (by linarith) S ω j i z h3 h4) hxB (fun v hv hvx => hrt.elig x (fun i => by simpa using hxB i) v hv hvx) le_rfl
    (fun t ht y z => ?_) (fun t ht y z => ?_) fun t ht => ?_
  · have h3 := hw t ht f₀ (nr Λ₁ k x) _ (fun y hy => (hf x hx y hy).1) y z
    rwa [← hf₀] at h3
  · have h3 := hw' t ht f₁ (nr Λ₁ k x) _ (fun y hy => (hf x hx y hy).2) y z
    rwa [← hf₁] at h3
  · have ht0 := hD.pos t ht
    have hq : 0 < R * uk S χ k t x ω := mul_pos (by linarith) (uk_pos _ _ _ _ _ _)
    have h3 : t * (η * (ε * k)) ≤ ε * k / 2 := by
      have h4 : t * η ≤ 1 / 2 := by
        rw [hη, mul_one_div, div_le_iff₀ (by positivity)]; linarith [hD.le t ht, le_abs_self b]
      calc t * (η * (ε * k)) = (t * η) * (ε * k) := by ring
        _ ≤ 1 / 2 * (ε * k) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by ring
    calc 2 ^ |Λ| * (3 + 3 * Λ₄) * ((k : ℝ) + 1) ^ 4 * (R * Real.exp (t * (η * (ε * k))) * uk S χ k t x ω)
        = (2 ^ |Λ| * (3 + 3 * Λ₄) * ((k : ℝ) + 1) ^ 4) * Real.exp (t * (η * (ε * k))) * (R * uk S χ k t x ω) := by ring
      _ ≤ Real.exp (ε * k / 2) * Real.exp (ε * k / 2) * (R * uk S χ k t x ω) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hthr ε k hε hε1 hk) (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (Real.exp_pos _).le) hq.le
      _ = R * Real.exp (ε * k) * uk S χ k t x ω := by rw [← Real.exp_add, add_halves]; ring

end ChargeContinuity.B5
