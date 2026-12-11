import MinkowskiContent.Prop92.Defs
import MinkowskiContent.Boundary.Lemma51

/-!
# Proposition 9.2′ (packet MB-4): the order of parameter choices

Blueprint B §5.4 "Parameter order", shortened for the subcritical route of this packet (see `Prop92/Main.lean`).
With `Δ = γ/ξ`, `Q = d/γ + γ/2`, `q⁺ = 2Q/ξ − Δ` and the cap exponent `P̂ > 1` of the MB-3 input:

1. `(q, P_m, α)` from MA-4's A5.0 (`α < Δ`, the boundary exponent of (5.3));
2. `s = min{1/4, (Δ − α)/(2α)}`, so `α(1 + s) < Δ`;
3. `p₁ = Δ + min{s/4, (q⁺ − Δ)/2} ∈ (Δ, q⁺)`, so `χ(p₁) > d` (single-cube moments, MB-2);
4. `κ = min{p₁ − Δ, (Δ − α(1+s))/2}`;
5. `θ = κ / (2(p₁ − Δ + κ)) ∈ (0, 1/2]` (the Hölder exponent of the Weyl continuity);
6. `P = min{P_m, P̂, (1 + χ(p₁)/d)/2, (Δ − κ)/(α(1+s))} > 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MinkowskiContent.Coarse (chi)

namespace MinkowskiContent.Prop92

/-- The exponents of Proposition 9.2′ and of the Weyl continuity (see the module docstring). -/
structure Params (d : ℕ) (γ ξ Pc : ℝ) where
  q : ℝ
  α : ℝ
  s : ℝ
  p₁ : ℝ
  κ : ℝ
  θ : ℝ
  P : ℝ
  hq0 : 0 < q
  hq : q < 2 * ((d : ℝ) / γ + γ / 2) / ξ
  hα0 : 0 < α
  hPα : P * α ≤ q
  hαq : ((d : ℝ) - 1) * q < chi ξ ((d : ℝ) / γ + γ / 2) q * α
  hPq : ((d : ℝ) - 1) * P < chi ξ ((d : ℝ) / γ + γ / 2) q
  hs0 : 0 < s
  hs : s ≤ 1 / 4
  hp₁ : γ / ξ < p₁
  hχ₁ : (d : ℝ) * P < chi ξ ((d : ℝ) / γ + γ / 2) p₁
  hκ0 : 0 < κ
  hκ₁ : κ ≤ p₁ - γ / ξ
  hκ₂ : κ ≤ γ / ξ + s - p₁
  hκΔ : κ < γ / ξ
  hPZ : P * α * (1 + s) ≤ γ / ξ - κ
  hP1 : 1 < P
  hPc : P ≤ Pc
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hθ : θ * (p₁ - γ / ξ + κ) ≤ κ / 2

namespace Params

variable {d : ℕ} {γ ξ Pc : ℝ} (pa : Params d γ ξ Pc)

theorem p₁_pos (hγ : 0 < γ) (hξ : 0 < ξ) : 0 < pa.p₁ := (div_pos hγ hξ).trans pa.hp₁

theorem P_pos : 0 < pa.P := zero_lt_one.trans pa.hP1

theorem one_le_P : 1 ≤ pa.P := pa.hP1.le

end Params

/-- **The parameter order** (blueprint B §5.4, adapted): the exponents exist for every subcritical `γ`, `ξ > 0` with
`Δ = γ/ξ > 1` and every cap exponent `P̂ > 1`. -/
theorem exists_params {d : ℕ} (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    (hΔ : 1 < γ / ξ) {Pc : ℝ} (hPc : 1 < Pc) : Nonempty (Params d γ ξ Pc) := by
  obtain ⟨q, Pm, α, hq1, hq2, hq3, hq4, hPm1, hPm2, hα1, hα2, hPmα, hq5⟩ :=
    MinkowskiContent.Boundary.exists_boundary_params hd hγ hγd hξ hΔ
  set Δ : ℝ := γ / ξ with hΔdef
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQdef
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hq0 : 0 < q := by linarith
  have hχq : 0 < chi ξ Q q := by linarith
  have hα0 : 0 < α := by
    have : 0 < ((d : ℝ) - 1) * q / chi ξ Q q := div_pos (by nlinarith) hχq
    linarith
  -- `q⁺ > Δ` (subcritical)
  have hqplus : Δ < 2 * Q / ξ - Δ := by
    have h := MinkowskiContent.Moments.sub_gamma_pos (d := d) hγ hγd
    rw [hΔdef, hQdef]
    have : γ / ξ < ((d : ℝ) / γ + γ / 2) / ξ := div_lt_div_of_pos_right (by linarith) hξ
    have e : 2 * ((d : ℝ) / γ + γ / 2) / ξ = 2 * (((d : ℝ) / γ + γ / 2) / ξ) := by ring
    rw [e]; linarith
  -- `s`
  set s : ℝ := min (1 / 4) ((Δ - α) / (2 * α)) with hsdef
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hs14 : s ≤ 1 / 4 := min_le_left _ _
  have hαs : α * (1 + s) < Δ := by
    have h1 : s ≤ (Δ - α) / (2 * α) := min_le_right _ _
    have h2 : α * s ≤ (Δ - α) / 2 := by
      calc α * s ≤ α * ((Δ - α) / (2 * α)) := mul_le_mul_of_nonneg_left h1 hα0.le
        _ = (Δ - α) / 2 := by field_simp
    nlinarith
  -- `p₁`
  set p₁ : ℝ := Δ + min (s / 4) ((2 * Q / ξ - Δ - Δ) / 2) with hp₁def
  have hm0 : 0 < min (s / 4) ((2 * Q / ξ - Δ - Δ) / 2) := lt_min (by positivity) (by linarith)
  have hp₁ : Δ < p₁ := by linarith
  have hp₁s : p₁ - Δ ≤ s / 4 := by have := min_le_left (s / 4) ((2 * Q / ξ - Δ - Δ) / 2); linarith
  have hp₁q : p₁ < 2 * Q / ξ - Δ := by
    have := min_le_right (s / 4) ((2 * Q / ξ - Δ - Δ) / 2); linarith
  have hχ₁ : (d : ℝ) < chi ξ Q p₁ := MinkowskiContent.Moments.lt_chi_of_mem d hγ.ne' hξ.ne' hp₁ hp₁q
  -- `κ`
  set κ : ℝ := min (p₁ - Δ) ((Δ - α * (1 + s)) / 2) with hκdef
  have hκ0 : 0 < κ := lt_min (by linarith) (by linarith)
  have hκ₁ : κ ≤ p₁ - Δ := min_le_left _ _
  have hκ₃ : κ ≤ (Δ - α * (1 + s)) / 2 := min_le_right _ _
  -- `θ`
  set θ : ℝ := κ / (2 * (p₁ - Δ + κ)) with hθdef
  have hden : 0 < 2 * (p₁ - Δ + κ) := by linarith
  have hθ0 : 0 < θ := div_pos hκ0 hden
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one hden]; linarith
  have hθ : θ * (p₁ - Δ + κ) ≤ κ / 2 := by
    have hne : p₁ - Δ + κ ≠ 0 := by linarith
    refine le_of_eq ?_
    rw [hθdef]; field_simp
  -- `P`
  have hαs0 : 0 < α * (1 + s) := by positivity
  set P : ℝ := min (min Pm Pc) (min ((1 + chi ξ Q p₁ / d) / 2) ((Δ - κ) / (α * (1 + s)))) with hPdef
  have hP1 : 1 < P := by
    rw [hPdef]
    refine lt_min (lt_min hPm1 hPc) (lt_min ?_ ?_)
    · have : 1 < chi ξ Q p₁ / d := by rw [one_lt_div hdpos]; exact hχ₁
      linarith
    · rw [one_lt_div hαs0]; linarith
  have hPPm : P ≤ Pm := (min_le_left _ _).trans (min_le_left _ _)
  have hPPc : P ≤ Pc := (min_le_left _ _).trans (min_le_right _ _)
  have hPχ : P ≤ (1 + chi ξ Q p₁ / d) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hPZ' : P ≤ (Δ - κ) / (α * (1 + s)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨q, α, s, p₁, κ, θ, P, hq0, hq2, hα0, ?_, ?_, ?_, hs0, hs14, hp₁, ?_, hκ0, hκ₁, ?_, ?_, ?_, hP1, hPPc,
    hθ0, hθ1, hθ⟩⟩
  · calc P * α ≤ Pm * α := mul_le_mul_of_nonneg_right hPPm hα0.le
      _ ≤ q := hPmα.le
  · rw [div_lt_iff₀ hχq] at hα1; linarith
  · have : ((d : ℝ) - 1) * P ≤ ((d : ℝ) - 1) * Pm := mul_le_mul_of_nonneg_left hPPm (by linarith)
    linarith
  · have h1 : (d : ℝ) * P ≤ d * ((1 + chi ξ Q p₁ / d) / 2) := mul_le_mul_of_nonneg_left hPχ hdpos.le
    have h2 : (d : ℝ) * ((1 + chi ξ Q p₁ / d) / 2) = (d + chi ξ Q p₁) / 2 := by field_simp
    linarith
  · linarith
  · have : α * (1 + s) < Δ := hαs
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hPZ' hαs0.le
    rw [div_mul_cancel₀ _ hαs0.ne'] at h1
    calc P * α * (1 + s) = P * (α * (1 + s)) := by ring
      _ ≤ Δ - κ := h1

end MinkowskiContent.Prop92
