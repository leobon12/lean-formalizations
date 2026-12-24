import SubcriticalLimit.A16Det
import SubcriticalLimit.A15Skel
import SubcriticalLimit.Cn2Full
import AllChargeCovariance.SkeAll
import NonposCharge.Proofs.S11SolA

/-!
# The critical modulus (1.2) for the field `h`

* `ae_family`: for a family `Λ ⊂ [c₋, c]` with `pE Λ A ≤ p₀(d,K)`: almost surely the internal form and the modulus, for `h`, **with one constant for all `ζ ∈ Λ`** (this is `StB04` for `Λ = ℚ ∩ [c-a,c)`).
* `ae_ec_lt_top`: the edge costs at `0` are finite, so `pE {c} A ≤ p₀` for large `A` (`exists_pE_le`).
* `main_of`: `StA15 d → StA16 d`; `main`: `StA16 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge SubcriticalLimit.Skel
open AllChargeCovariance (IsStrongMetric)
open HigherDimLQGMetric (addFun ofCont normLGFLaw)
open HigherDimLFPP.DGZ (latPt cbox obox isOpen_obox convex_obox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace SubcriticalLimit.A16

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ}

/-! ### The Weyl law between `X` and `h` -/

/-- `D_h = e^{ζG} · D_X` and `D_X = e^{-ζG} · D_h`, almost surely for all `ζ ∈ Λ` -/
theorem ae_weyl (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ,
    IsLocallyRegular (D ζ (S.Hfine ω)).toExtMetric ∧ IsLocallyRegular (D ζ (S.h ω)).toExtMetric ∧
    (D ζ (S.h ω)).toExtMetric = weylMet (D ζ (S.Hfine ω)).toExtMetric (fun x => Real.exp (ζ * S.G ω x)) ∧
    (D ζ (S.Hfine ω)).toExtMetric = weylMet (D ζ (S.h ω)).toExtMetric (fun x => Real.exp (ζ * (-S.G ω) x)) := by
  have := S.isProbabilityMeasure
  refine (ae_ball_iff hD.countable).2 fun ζ hζ => ?_
  have hZ := (hD.strong ζ hζ).strong
  have h0 := (hD.subset hζ).1
  filter_upwards [AllChargeCovariance.Ske.ae_weylMet_adm hd h0 hZ P (Proofs.isLGFPlusCont_Hfine hd S),
    AllChargeCovariance.Ske.ae_weylMet_adm hd h0 hZ P (ST.isLGFPlusCont (S.isNormalizedLGF_h hd))] with ω h1 h2
  refine ⟨h1.1, h2.1, h1.2 (S.G ω), ?_⟩
  have h3 : addFun (S.h ω) (-S.G ω) = S.Hfine ω := by
    change S.Hfine ω + ofCont (S.G ω) + ofCont (-S.G ω) = S.Hfine ω
    rw [add_assoc, ← HigherDimLQGMetric.ofCont_add, add_neg_cancel, HigherDimLQGMetric.ofCont_zero, add_zero]
  rw [← h2.2 (-S.G ω), h3]

omit [NeZero d] in
/-- a continuous function is bounded on a box, by a number `≥ 0` -/
theorem exists_bound (f : C(Space d, ℝ)) (r : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cbox (0 : Space d) r, f x ≤ B := by
  obtain ⟨B, hB⟩ := (Skel.isCompact_cbox (0 : Space d) r).bddAbove_image f.continuous.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-! ### Finite edge costs -/

theorem ae_ec_lt_top (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) {ζ : ℝ} (hζ : ζ ∈ Λ) {v' : Zd d} (hv : LAdj 0 v') : ∀ᵐ ω ∂P, ec S D ζ 0 0 v' ω < ∞ := by
  have := S.isProbabilityMeasure
  have hn := S.isNormalizedLGF_h hd
  have hp0 : latPt (msh 0) (0 : Zd d) = 0 := by ext i; simp [latPt]
  have h0 : (0 : Space d) ∈ obox (0 : Space d) 2 := fun i => by simp
  have h1 : latPt (msh 0) v' ∈ obox (0 : Space d) 2 := fun i => by
    have h2 : |(0 : Zd d) i - v' i| ≤ 1 := (Finset.single_le_sum (f := fun i => |(0 : Zd d) i - v' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hv.le
    rw [Pi.zero_apply, zero_sub, abs_neg] at h2
    have h3 : |(v' i : ℝ)| ≤ 1 := by exact_mod_cast h2
    have h4 : latPt (msh 0) v' i - (0 : Space d) i = v' i := by
      change msh 0 * (v' i : ℝ) - 0 = _
      rw [msh_zero, one_mul, sub_zero]
    rw [h4]; linarith
  have h2 := Cn2.ae_internal_lt_top hd (hD.subset hζ) (hD.strong ζ hζ) ⟨obox (0 : Space d) 2, isOpen_obox 0 2⟩ ⟨⟨0, h0⟩, (convex_obox (0 : Space d) 2).isPreconnected⟩ h0 h1
  rw [← ST.map_eq_normLGFLaw (by omega) hn] at h2
  filter_upwards [ae_of_ae_map hn.1.measurable.aemeasurable h2, ae_weyl hd S hD] with ω h3 h4
  obtain ⟨-, h5, -, h6⟩ := h4 ζ hζ
  obtain ⟨B, -, hB⟩ := exists_bound (-S.G ω) 2
  rw [ec, Xf_zero, hp0, msh_zero, mul_one, ← msh_zero, h6]
  refine (Proofs.intDist_weylMet_le h5 (by fun_prop) (fun x => Real.exp_pos _) (Real.exp_pos (ζ * B))
    (fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB x hx) (hD.subset hζ).1.le)) _ _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact (Proofs.intDist_anti _ (HigherDimLFPP.DGZ.obox_subset_cbox _ _) _ _).trans_lt h3

/-! ### The family -/

/-- events of probability `≥ 1 - ε` for every `ε > 0` -/
theorem ae_of_forall_eps {p : Ω → Prop} (h : ∀ ε : ℝ, 0 < ε → ∃ E : Set Ω, P Eᶜ ≤ ENNReal.ofReal ε ∧ ∀ ω ∈ E, p ω) : ∀ᵐ ω ∂P, p ω := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨E, hE, hp⟩ := h ε hε
  rw [zero_add]
  refine (measure_mono fun ω (hω : ¬ p ω) hc => hω (hp ω hc)).trans (hE.trans_eq (ENNReal.ofReal_coe_nnreal))

/-- **The modulus for `h`, for a family.** `p₀` depends on `(d, K)` only; almost surely one constant for all `ζ ∈ Λ`. -/
theorem ae_family (hd : 3 ≤ d) (h15 : StA15 d) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ cm θ : ℝ, 0 < cm → (∀ ζ ∈ Λ, cm ≤ ζ) → 0 < θ → θ < cm / (2 * √(2 * d)) →
      ∀ A : ℝ, 0 < A → pE S D Λ A ≤ ENNReal.ofReal p₀ → ∀ᵐ ω ∂P, ∀ R : ℕ,
        (∃ C : ℝ, ∀ ζ ∈ Λ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D ζ (S.h ω) (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) ∧
        ∃ (m₀ : ℕ) (C : ℝ), 1 ≤ m₀ ∧ 0 ≤ C ∧ ∀ ζ ∈ Λ, ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
          intDist (D ζ (S.h ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-θ)) := by
  obtain ⟨p₀, hp₀, H⟩ := h15 K
  refine ⟨p₀, hp₀, fun {Ω} _ {P} S Λ D hD cm θ hcm hcmΛ hθ hθ' A hA hpE => ae_all_iff.2 fun R => ?_⟩
  -- the bound for `X`
  have h1 : ∀ᵐ ω ∂P, ∃ (m₀ : ℕ) (C₀ : ℝ), 1 ≤ m₀ ∧ 0 < C₀ ∧ ∀ ζ ∈ Λ, ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
      intDist (D ζ (S.Hfine ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C₀ * A * (m : ℝ) ^ (-θ)) := by
    refine ae_of_forall_eps fun ε hε => ?_
    obtain ⟨m₀, C₀, hm₀, hC₀, h⟩ := H S R cm θ ε hcm hθ hθ' hε
    obtain ⟨E, -, hE, hE'⟩ := h Λ D hD hcmΛ A hA hpE
    exact ⟨E, hE, fun ω hω => ⟨m₀, C₀, hm₀, hC₀, hE' ω hω⟩⟩
  filter_upwards [h1, ae_weyl hd S hD] with ω ⟨m₀, C₀, hm₀, hC₀, h2⟩ hW
  obtain ⟨B, hB0, hB⟩ := exists_bound (S.G ω) (R + 10)
  set M : ℝ := Real.exp (zetaC d * B) with hM
  have hC : 0 ≤ M * (C₀ * A) := by positivity
  have hint : ∀ ζ ∈ Λ, ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
      intDist (D ζ (S.h ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (M * (C₀ * A) * (m : ℝ) ^ (-θ)) := by
    intro ζ hζ m hm x hx y hy hxy
    obtain ⟨h3, -, h4, -⟩ := hW ζ hζ
    have hsub : ∀ w ∈ cbox x (10 * Real.exp (-m)), Real.exp (ζ * S.G ω w) ≤ M := fun w hw => by
      have h5 : w ∈ cbox (0 : Space d) (R + 10) := fun i => by
        have h6 := hw i
        have h7 := hx i
        have h8 := abs_sub_le (w i) (x i) ((0 : Space d) i)
        have h9 : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 m.cast_nonneg)
        linarith
      have h10 := hD.subset hζ
      exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (hB w h5) h10.1.le).trans (mul_le_mul_of_nonneg_right h10.2 hB0))
    rw [h4]
    refine (Proofs.intDist_weylMet_le h3 (by fun_prop) (fun x => Real.exp_pos _) (Real.exp_pos _) hsub x y).trans ((mul_le_mul' le_rfl (h2 ζ hζ m hm x hx y hy hxy)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
  exact ⟨⟨_, fun ζ hζ x y hx hy h0 h1 => modulus_of_internal hθ hC hm₀ (hint ζ hζ) hx hy h0 h1⟩, m₀, _, hm₀, hC, hint⟩

/-! ### The statement -/

/-- **`StA16` from `StA15`.** -/
theorem main_of (hd : 3 ≤ d) (h15 : StA15 d) : StA16 d := by
  intro K Ω _ P S D hD θ hθ R
  obtain ⟨p₀, hp₀, H⟩ := ae_family hd h15 K
  have hc : 0 < zetaC d := ST.zetaC_pos (by omega)
  have hF : IsFam {zetaC d} fun _ => D := ⟨countable_singleton _, by rintro _ rfl; exact ⟨hc, le_rfl⟩, by rintro _ rfl; exact hD⟩
  obtain ⟨A, hA, hpE⟩ := exists_pE_le S hF (finite_singleton _) (fun ζ hζ v' hv => ae_ec_lt_top hd S hF hζ hv) (ENNReal.ofReal_pos.2 hp₀)
  filter_upwards [H S _ _ hF (zetaC d) θ hc (by rintro _ rfl; exact le_rfl) hθ.1 hθ.2 A hA (hpE A le_rfl)] with ω h
  obtain ⟨⟨C, h1⟩, m₀, C', -, -, h2⟩ := h R
  exact ⟨⟨C, h1 _ rfl⟩, m₀, C', h2 _ rfl⟩

/-- **`StA16`, critical modulus.** -/
theorem main (hd : 3 ≤ d) : StA16 d := main_of hd (A15.main hd)

end SubcriticalLimit.A16
