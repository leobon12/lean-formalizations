import MinkowskiContent.Neighbour.Moments
import MinkowskiContent.Moments.Scale

/-!
# Lemma 8.1′ in the blueprint's form (blueprint B §4, Lemma 4.1 = D4; packet MB-2)

Source: [MC] §8 (Lemma 8.1); blueprint `blueprint/B.md` §4 (Lemma 4.1 = Lemma 8.1′, parameters items 1–6, with the
changed exponents) and §5.3 (ii)/§5.5 (a) (Weyl factors).

* `exists_forall_mul_lt_chi_mul`, `exists_forall_mul_lt_chi_mul₂` (the choice of `R`, blueprint §4 items 4–6): if
  `c < χ(x)` then `cR < χ(Rx)` for all `R ∈ [1, R₀]`, some `R₀ > 1`;
* **`lemma81`** (**Lemma 8.1′**, with Weyl factors): `d ≥ 2`, `Q = d/γ + γ/2`, `Δ = γ/ξ`, `q⁺ = 2Q/ξ − Δ`; for
  `Δ < Δ″ ≤ λ < q⁺` there is `R₀ > 1` such that for every `R ∈ [1, R₀]` (so `R` may be decreased with `Δ″`, `λ` fixed)
  there is `C` with, for all cubes `A = cube a r`, `B = cube a' r` of side `0 < r ≤ 1` (any positions), all `ε > 0` and
  all deterministic `g` with `ξ g ≤ b′` on `3A` (`b′ ≥ 0`):
  `E[min{V_ε(A; D_{X+g}), V_ε(B; D_{X+g})}^R] ≤ C e^{Rλb′} min{ε^{−RΔ″}, ε^{−Rλ}}`;
* `lemma81_fieldX`: the case `g = 0` (`D_X`), `E[min{V_ε(A), V_ε(B)}^R] ≤ C min{ε^{−RΔ″}, ε^{−Rλ}}`.

The proof is `Neighbour/Moments.lean` (the `R`-th moment of a single excess, from MA-4's (5.3)) at the exponents
`p₁ = RΔ″`, `p₂ = Rλ`, which satisfy `χ(pᵢ) > dR` for `R` close to `1` because `χ > d` on `(Δ, q⁺)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Neighbour

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Scale (cubeExcess)

variable {d : ℕ}

/-! ## Parameters (blueprint B §4, items 4–6) -/

/-- If `c < χ(x)`, then `c R < χ(R x)` for every `R ∈ [1, R₀]`, for some `R₀ > 1` (continuity at `R = 1`). -/
theorem exists_forall_mul_lt_chi_mul {ξ Q x c : ℝ} (h : c < chi ξ Q x) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℝ, 1 ≤ R → R ≤ R₀ → c * R < chi ξ Q (R * x) := by
  have hcont : Continuous fun R : ℝ => chi ξ Q (R * x) - c * R := by
    unfold chi; fun_prop
  have h1 : (0 : ℝ) < chi ξ Q (1 * x) - c * 1 := by rw [one_mul, mul_one]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hcont.tendsto 1).eventually (lt_mem_nhds h1))
  refine ⟨1 + δ / 2, by linarith, fun R hR1 hR2 => ?_⟩
  have hdist : dist R 1 < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have := hball hdist
  linarith

/-- Two exponents at once: `c R < χ(R x)` and `c R < χ(R y)` for every `R ∈ [1, R₀]`. -/
theorem exists_forall_mul_lt_chi_mul₂ {ξ Q x y c : ℝ} (hx : c < chi ξ Q x) (hy : c < chi ξ Q y) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℝ, 1 ≤ R → R ≤ R₀ → c * R < chi ξ Q (R * x) ∧ c * R < chi ξ Q (R * y) := by
  obtain ⟨R₁, h₁, hR₁⟩ := exists_forall_mul_lt_chi_mul hx
  obtain ⟨R₂, h₂, hR₂⟩ := exists_forall_mul_lt_chi_mul hy
  exact ⟨min R₁ R₂, lt_min h₁ h₂, fun R h1 h2 =>
    ⟨hR₁ R h1 (h2.trans (min_le_left _ _)), hR₂ R h1 (h2.trans (min_le_right _ _))⟩⟩

/-! ## Lemma 8.1′ -/

section Lemma81

variable [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Lemma 8.1′ (blueprint B §4, Lemma 4.1; D4), with Weyl factors.** Let `d ≥ 2`, `Q = d/γ + γ/2`, `Δ = γ/ξ`,
`q⁺ = 2Q/ξ − Δ` and `Δ < Δ″ ≤ λ < q⁺`. Then there is `R₀ > 1` such that for every `R ∈ [1, R₀]` there is `C` with: for
all cubes `A = cube a r`, `B = cube a' r` of side `0 < r ≤ 1` (any positions), all `ε > 0` and all deterministic
`g ∈ C(ℝ^d)` with `ξ g ≤ b′` on `3A` (`b′ ≥ 0`),
`E[min{V_ε(A; D_{X+g}), V_ε(B; D_{X+g})}^R] ≤ C e^{Rλb′} min{ε^{−RΔ″}, ε^{−Rλ}}`. -/
theorem lemma81 (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) (hW : IsWhiteNoise P W) {Δ'' lam : ℝ}
    (h1 : γ / ξ < Δ'') (h2 : Δ'' ≤ lam) (h3 : lam < 2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℝ, 1 ≤ R → R ≤ R₀ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : C(Rd d, ℝ)) (b' : ℝ) (a a' : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → 0 ≤ b' →
        (∀ x ∈ tripleCube a r, ξ * g x ≤ b') → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, min (cubeExcess (D (addFun (fieldX P W ω) g)) ε a r)
              (cubeExcess (D (addFun (fieldX P W ω) g)) ε a' r) ^ R ∂P ≤
            ENNReal.ofReal (C * Real.exp (R * lam * b') * min (ε ^ (-(R * Δ''))) (ε ^ (-(R * lam)))) := by
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQ
  have hΔ0 : 0 < γ / ξ := div_pos hγ hξ
  have hχ1 : (d : ℝ) < chi ξ Q Δ'' :=
    MinkowskiContent.Moments.lt_chi_of_mem d hγ.ne' hξ.ne' h1 (lt_of_le_of_lt h2 h3)
  have hχ2 : (d : ℝ) < chi ξ Q lam :=
    MinkowskiContent.Moments.lt_chi_of_mem d hγ.ne' hξ.ne' (lt_of_lt_of_le h1 h2) h3
  obtain ⟨R₀, hR₀, hpar⟩ := exists_forall_mul_lt_chi_mul₂ hχ1 hχ2
  refine ⟨R₀, hR₀, fun R hR1 hR2 => ?_⟩
  obtain ⟨hk₁, hk₂⟩ := hpar R hR1 hR2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdR : (d : ℝ) ≤ (d : ℝ) * R := le_mul_of_one_le_right hd0 hR1
  have hp₁ : 0 < R * Δ'' := mul_pos (by linarith) (by linarith)
  have hp₂ : 0 < R * lam := mul_pos (by linarith) (by linarith)
  have hp₁₂ : R * Δ'' ≤ R * lam := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hκ₁0 : 0 ≤ chi ξ Q (R * Δ'') := by linarith
  have hκ₂0 : 0 ≤ chi ξ Q (R * lam) := by linarith
  obtain ⟨C, hC, h⟩ := lintegral_min_cubeExcess_addFun_rpow_le_min hd hξ hD hW hR1 hp₁ hk₁ hp₂ hk₂
  refine ⟨C, hC, fun g b' a a' r hr hr1 hb'0 hb ε hε => (h g b' a a' r hr hr1 hb ε hε).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have hr₁ : r ^ chi ξ Q (R * Δ'') ≤ 1 := Real.rpow_le_one hr.le hr1 hκ₁0
  have hr₂ : r ^ chi ξ Q (R * lam) ≤ 1 := Real.rpow_le_one hr.le hr1 hκ₂0
  have he : Real.exp (R * Δ'' * b') ≤ Real.exp (R * lam * b') :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hp₁₂ hb'0)
  have hε₁ : 0 ≤ ε ^ (-(R * Δ'')) := Real.rpow_nonneg hε.le _
  have hε₂ : 0 ≤ ε ^ (-(R * lam)) := Real.rpow_nonneg hε.le _
  have hE := Real.exp_pos (R * lam * b')
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [mul_min_of_nonneg _ _ hE.le]
  refine min_le_min ?_ ?_
  · calc Real.exp (R * Δ'' * b') * ε ^ (-(R * Δ'')) * r ^ chi ξ Q (R * Δ'')
        ≤ Real.exp (R * lam * b') * ε ^ (-(R * Δ'')) * 1 := by gcongr
      _ = _ := mul_one _
  · calc Real.exp (R * lam * b') * ε ^ (-(R * lam)) * r ^ chi ξ Q (R * lam)
        ≤ Real.exp (R * lam * b') * ε ^ (-(R * lam)) * 1 := by gcongr
      _ = _ := mul_one _

/-- **Lemma 8.1′ for `D_X`** (`g = 0`): `E[min{V_ε(A; D_X), V_ε(B; D_X)}^R] ≤ C min{ε^{−RΔ″}, ε^{−Rλ}}`. -/
theorem lemma81_fieldX (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) (hW : IsWhiteNoise P W) {Δ'' lam : ℝ}
    (h1 : γ / ξ < Δ'') (h2 : Δ'' ≤ lam) (h3 : lam < 2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℝ, 1 ≤ R → R ≤ R₀ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a a' : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, min (cubeExcess (D (fieldX P W ω)) ε a r) (cubeExcess (D (fieldX P W ω)) ε a' r) ^ R ∂P ≤
          ENNReal.ofReal (C * min (ε ^ (-(R * Δ''))) (ε ^ (-(R * lam)))) := by
  obtain ⟨R₀, hR₀, h⟩ := lemma81 hd hγ hξ hD hW h1 h2 h3
  refine ⟨R₀, hR₀, fun R hR1 hR2 => ?_⟩
  obtain ⟨C, hC, hb⟩ := h R hR1 hR2
  refine ⟨C, hC, fun a a' r hr hr1 ε hε => ?_⟩
  have := hb 0 0 a a' r hr hr1 le_rfl (fun x _ => by simp) ε hε
  simpa only [HigherDimLQGMetric.addFun_zero, mul_zero, Real.exp_zero, mul_one] using this

end Lemma81

end MinkowskiContent.Neighbour
